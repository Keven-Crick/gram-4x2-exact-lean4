-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Opposites

namespace GramObstructions.C42

open Std Lean.Grind

universe u v

private theorem liftMinorAt {F : Type u} [Field F] {R : Type v}
    (U : R → Fin 3 → F) (D : R → Mat F 4 4)
    (h : ∀ p q, ∃ z : Fin 3 → F, ∀ r, D r p q = finSum 3 (fun k => U r k * z k))
    (i j : J) : ∃ v : J → F, ∀ r,
      c2 (D r) i j = finSum 6 (fun k => mon (U r) k * v k) := by
  obtain ⟨a, ha⟩ := h (lo i) (lo j)
  obtain ⟨b, hb⟩ := h (hi i) (hi j)
  obtain ⟨c, hc⟩ := h (hi i) (lo j)
  obtain ⟨d, hd⟩ := h (lo i) (hi j)
  let e (s t : Fin 3) : F := a s * b t - c s * d t
  let v (k : J) : F :=
    match k.val with
    | 0 => e 0 0
    | 1 => e 0 1 + e 1 0
    | 2 => e 0 2 + e 2 0
    | 3 => e 1 1
    | 4 => e 1 2 + e 2 1
    | _ => e 2 2
  refine ⟨v, ?_⟩
  intro r
  unfold c2
  rw [ha r, hb r, hc r, hd r]
  simp only [finSum]
  let x := U r 0
  let y := U r 1
  let z := U r 2
  change
    (0 + x * a 0 + y * a 1 + z * a 2) * (0 + x * b 0 + y * b 1 + z * b 2) -
      (0 + x * c 0 + y * c 1 + z * c 2) * (0 + x * d 0 + y * d 1 + z * d 2) =
    0 + x * x * e 0 0 + x * y * (e 0 1 + e 1 0) + x * z * (e 0 2 + e 2 0) +
      y * y * e 1 1 + y * z * (e 1 2 + e 2 1) + z * z * e 2 2
  dsimp only [e]
  grind

theorem spaceLaw {F : Type u} [Field F] (X : SatFrame F) :
    ∃ D : (Fin 3 → F) → Mat F 4 4,
      (∀ t, D (X.U t) = off X.W t) ∧
      (∀ (x y : Fin 3 → F) (s : F),
        D (fun i => x i + s * y i) = fun p q => D x p q + s * D y p q) ∧
      ∀ z r, ∃ c : F, act (c2 (D z)) (X.B r) = fun l => c * planeP X r l := by
  classical
  have hoff (p q : I) := X.parametrizes (fun t => off X.W t p q) (offZero X.W p q)
  let a (p q : I) := Classical.choose (hoff p q)
  let D (z : Fin 3 → F) : Mat F 4 4 := fun p q =>
    finSum 3 (fun k => z k * a p q k)
  have hD (t : T) : D (X.U t) = off X.W t := by
    funext p q
    exact (Classical.choose_spec (hoff p q) t).symm
  let M : Mat F 6 6 := fun k t => mon (X.U (X.f t)) k
  let m (z : Fin 3 → F) : Mat F 6 1 := fun k _ => mon z k
  have hLM : mul X.L M = eye F 6 := X.leftM
  have hML : mul M X.L = eye F 6 := flipInv hLM
  have interp (z : Fin 3 → F) (l h : J) :
      c2 (D z) l h = finSum 6 (fun t => c2 (off X.W (X.f t)) l h * mul X.L (m z) t 0) := by
    obtain ⟨v, hv⟩ := liftMinorAt (fun z : Fin 3 → F => z) D
      (fun p q => ⟨a p q, fun _ => rfl⟩) l h
    let V : Mat F 1 6 := fun _ k => v k
    have eval (y : Fin 3 → F) : c2 (D y) l h = mul V (m y) 0 0 :=
      (hv y).trans (finSum_congr (fun k => by change mon y k * v k = v k * mon y k; grind))
    have sample (t : J) : mul V M 0 t = c2 (off X.W (X.f t)) l h :=
      (eval (X.U (X.f t))).symm.trans (by rw [hD])
    calc
      _ = mul V (m z) 0 0 := eval z
      _ = mul (mul V M) (mul X.L (m z)) 0 0 := by
        rw [mul_assoc V M, ← mul_assoc M X.L, hML, eye_mul]
      _ = _ := finSum_congr (fun t => by rw [sample])
  have contract (z : Fin 3 → F) (r l : J) :
      act (c2 (D z)) (X.B r) l = mul X.L (m z) r 0 * block X.W 0 l (X.f r) := by
    let g (t : J) := mul X.L (m z) t 0 * block X.W 0 l (X.f t)
    let Q : Mat F 6 6 := fun h t => block X.W 1 h (X.f t)
    have hBQ : mul X.B Q = eye F 6 := X.leftQ
    calc
      _ = finSum 6 (fun h => finSum 6 (fun t => g t * (X.B r h * Q h t))) := by
        change finSum 6 (fun h => c2 (D z) l h * X.B r h) = _
        apply finSum_congr
        intro h
        rw [interp z l h, ← finSum_mul_right]
        apply finSum_congr
        intro t
        rw [blocks]
        dsimp only [g, Q]
        grind
      _ = finSum 6 (fun t => finSum 6 (fun h => g t * (X.B r h * Q h t))) :=
        finSum_comm 6 6 _
      _ = finSum 6 (fun t => g t * eye F 6 r t) := by
        apply finSum_congr
        intro t
        rw [finSum_mul_left]
        change g t * mul X.B Q r t = _
        rw [hBQ]
      _ = g r := by
        rw [finSum_eq_single r (fun t => g t * eye F 6 r t)]
        · simp only [eye, ite_true, Semiring.mul_one]
        · intro t ht
          simp only [eye, ite_eq_right (Ne.symm ht), Semiring.mul_zero]
  refine ⟨D, hD, ?_, ?_⟩
  · intro x y s
    funext p q
    dsimp only [D]
    rw [← finSum_mul_left, ← finSum_add]
    exact finSum_congr (fun k => by grind)
  · intro z r
    refine ⟨mul X.L (m z) r 0, ?_⟩
    funext l
    exact contract z r l

#print axioms spaceLaw

end GramObstructions.C42
