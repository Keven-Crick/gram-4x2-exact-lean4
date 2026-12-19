-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Incidence
import GramObstructions.SpaceLaw

namespace GramObstructions.C42

open Std Lean.Grind

private theorem rowCompoundMul {F : Type u} [Field F] (L E : Mat F 4 4) :
    mul (c2 L) (c2 E) = c2 (mul L E) := by
  funext i j
  let x : I → F := fun k => E k (lo j)
  let y : I → F := fun k => E k (hi j)
  have column (D : Mat F 4 4) (k : J) :
      c2 D k j = wedge (fun r => D r (lo j)) (fun r => D r (hi j)) k := by
    unfold c2 wedge
    grind
  have he : (fun k => c2 E k j) = wedge x y := funext (column E)
  change act (c2 L) (fun k => c2 E k j) i = c2 (mul L E) i j
  rw [he, wedgeMap]
  exact (column (mul L E) i).symm

theorem rowDirections {F : Type u} [Field F] (X : SatFrame F)
    (L : Mat F 4 4) (f : J → J)
    (_inj : ∀ i j, f i = f j → i = j)
    (sur : ∀ j, ∃ i, f i = j)
    (axis : ∀ i, OnAxis (act (c2 L) (planeP X (f i))) i)
    (A : Mat F 4 4)
    (h : ∀ r, ∃ c : F, act (c2 A) (X.B r) = fun l => c * planeP X r l)
    (i : J) : ∃ c : F, ∀ j, c2 (mul L A) i j = c * block X.W 1 j (X.f (f i)) := by
  let D := c2 (mul L A)
  have contractZero (r : J) (hr : r ≠ f i) : act D (X.B r) i = 0 := by
    obtain ⟨k, hk⟩ := sur r
    have hik : i ≠ k := fun e => hr (hk.symm.trans (congrArg f e.symm))
    have hz : act (c2 L) (planeP X r) i = 0 := by
      rw [← hk]
      exact (axis k).2 i hik
    obtain ⟨c, hc⟩ := h r
    let b : Mat F 6 1 := fun j _ => X.B r j
    calc
      act D (X.B r) i = mul (mul (c2 L) (c2 A)) b i 0 := by
        rw [rowCompoundMul] <;> rfl
      _ = act (c2 L) (act (c2 A) (X.B r)) i := by
        rw [mul_assoc] <;> rfl
      _ = c * act (c2 L) (planeP X r) i := by
        rw [hc]
        unfold act
        rw [← finSum_mul_left]
        exact finSum_congr (fun j => by grind)
      _ = 0 := by rw [hz, Semiring.mul_zero]
  let Q : Mat F 6 6 := fun j r => block X.W 1 j (X.f r)
  let BT : Mat F 6 6 := fun j r => X.B r j
  let QT : Mat F 6 6 := fun r j => Q j r
  have hBQ : mul X.B Q = eye F 6 := X.leftQ
  have hQB : mul Q X.B = eye F 6 := flipInv hBQ
  have hInv : mul BT QT = eye F 6 := by
    funext j k
    calc
      mul BT QT j k = mul Q X.B k j := finSum_congr (fun r => by
        change X.B r j * Q k r = Q k r * X.B r j
        grind)
      _ = eye F 6 j k := by rw [hQB]; simp only [eye, eq_comm]
  refine ⟨act D (X.B (f i)) i, ?_⟩
  intro j
  calc
    D i j = mul D (mul BT QT) i j := by rw [hInv, mul_eye]
    _ = mul (mul D BT) QT i j := by rw [mul_assoc]
    _ = act D (X.B (f i)) i * Q j (f i) := by
      change finSum 6 (fun r => act D (X.B r) i * Q j r) = _
      apply finSum_eq_single
      intro r hr
      rw [contractZero r hr, Semiring.zero_mul]

#print axioms rowDirections

end GramObstructions.C42
