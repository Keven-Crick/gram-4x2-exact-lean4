import GramObstructions.Compound

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem edgeCut {F : Type u} [Field F] (P : Mat F 6 9) (C : Mat F 9 6)
    (d : Mat F 9 4) (a : J → F) (nz : ∀ i, a i ≠ 0) (good : J → Prop)
    (span : mul P C = eye F 6)
    (kernel : ∀ i j, finSum 9 (fun t => d t i * C t j) = 0)
    (support : ∀ t, ∃ e : J, ∃ s : F,
      (∀ i, d t i = s * ((if i = lo e then 1 else 0) - (if i = hi e then 1 else 0))) ∧
      (∀ j, j ≠ e → P j t = 0) ∧ (¬ good e → P e t = a e * s))
    (v : I → F) (constant : ∀ e, good e → v (lo e) = v (hi e)) :
    ∀ i j, v i = v j := by
  classical
  let w : J → F := fun e => (v (lo e) - v (hi e)) / a e
  have scaled (e : J) : a e * w e = v (lo e) - v (hi e) := by
    have ha := nz e
    dsimp [w]
    grind
  let W : Mat F 1 6 := fun _ e => w e
  let V : Mat F 1 4 := fun _ i => v i
  let D : Mat F 4 9 := fun i t => d t i
  have indicator (k : I) :
      finSum 4 (fun i => (if i = k then 1 else 0) * v i) = v k := by
    rw [finSum_eq_single k (fun i => (if i = k then 1 else 0) * v i)]
    · simp [Semiring.one_mul]
    · intro i hi
      simp only [ite_eq_right hi]
      grind
  have columns : mul W P = mul V D := by
    funext r t
    obtain ⟨e, s, hd, hp, hn⟩ := support t
    change finSum 6 (fun j => w j * P j t) = finSum 4 (fun i => v i * d t i)
    calc
      finSum 6 (fun j => w j * P j t) = w e * P e t := by
        apply finSum_eq_single
        intro j hj
        rw [hp j hj]
        grind
      _ = s * (v (lo e) - v (hi e)) := by
        by_cases hg : good e
        · have hv := constant e hg
          have hs := scaled e
          have ha := nz e
          have hw : w e = 0 := by grind
          rw [hw, hv]
          grind
        · rw [hn hg]
          calc
            w e * (a e * s) = s * (a e * w e) := by grind
            _ = s * (v (lo e) - v (hi e)) := by rw [scaled e]
      _ = finSum 4 (fun i => v i * d t i) := by
        symm
        calc
          finSum 4 (fun i => v i * d t i) =
              finSum 4 (fun i => s * ((if i = lo e then 1 else 0) * v i -
                (if i = hi e then 1 else 0) * v i)) := by
            apply finSum_congr
            intro i
            rw [hd i]
            grind
          _ = s * (v (lo e) - v (hi e)) := by
            rw [finSum_mul_left, finSum_sub, indicator (lo e), indicator (hi e)]
  have killed : mul D C = (fun _ _ => 0) := by
    funext i j
    exact kernel i j
  have zero (e : J) : w e = 0 := calc
    w e = mul W (mul P C) 0 e := by rw [span, mul_eye]
    _ = mul (mul W P) C 0 e := by rw [mul_assoc]
    _ = mul V (mul D C) 0 e := by rw [columns, mul_assoc]
    _ = 0 := by
      rw [killed]
      change finSum 4 (fun i => v i * 0) = 0
      exact (finSum_congr (g := fun _ => 0) (fun _ => by grind)).trans (finSum_zero 4)
  have equal (e : J) : v (lo e) = v (hi e) := by
    have h := scaled e
    rw [zero e] at h
    grind
  have fromZero (i : I) : v 0 = v i := by
    have vertexCases : ∀ k : I, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases vertexCases i with h | h | h | h
    · rw [h]
    · rw [h]
      exact equal 0
    · rw [h]
      exact equal 1
    · rw [h]
      exact equal 2
  intro i j
  exact (fromZero i).symm.trans (fromZero j)

end GramObstructions.C42
