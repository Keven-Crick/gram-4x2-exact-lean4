-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.DiagonalMinors
import GramObstructions.ExteriorMap

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

private theorem normalizeCompoundMul (L E : Mat F 4 4) :
    mul (c2 L) (c2 E) = c2 (mul L E) := by
  funext i j
  let x : I → F := fun k => E k (lo j)
  let y : I → F := fun k => E k (hi j)
  have column (A : Mat F 4 4) (k : J) :
      c2 A k j = wedge (fun r => A r (lo j)) (fun r => A r (hi j)) k := by
    unfold c2 wedge; grind
  have he : (fun k => c2 E k j) = wedge x y := funext (column E)
  change act (c2 L) (fun k => c2 E k j) i = c2 (mul L E) i j
  rw [he, wedgeMap]
  exact (column (mul L E) i).symm

private theorem normalizeCompoundEye : c2 (eye F 4) = eye F 6 := by
  have casesJ : ∀ i : J, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    decide
  funext i j
  rcases casesJ i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases casesJ j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (disch := decide) only [c2, lo, hi, eye, ite_eq_left, ite_eq_right] <;> grind

private theorem mulAddLeft (A B R : Mat F 4 4) :
    mul (fun p q => A p q + B p q) R =
      (fun p q => mul A R p q + mul B R p q) := by
  funext p q
  unfold mul
  calc
    _ = finSum 4 (fun k => A p k * R k q + B p k * R k q) :=
      finSum_congr (fun k => by grind)
    _ = _ := finSum_add 4 _ _

theorem normalize {F : Type u} [Field F] (A B R : Mat F 4 4)
    (inv : mul B R = eye F 4)
    (h : ∀ i : J, ∃ c : F, ∀ j : J,
      c2 (fun p q => A p q + B p q) i j - c2 A i j = c * c2 B i j) :
    ∀ p q : I, p ≠ q → mul A R p q = 0 := by
  have hc : mul (c2 B) (c2 R) = eye F 6 := by
    rw [normalizeCompoundMul, inv, normalizeCompoundEye]
  apply diagPolar (mul A R)
  intro i j hij
  obtain ⟨c, hrow⟩ := h i
  have hdiff :
      mul (c2 (fun p q => A p q + B p q)) (c2 R) i j -
        mul (c2 A) (c2 R) i j = c * eye F 6 i j := by
    calc
      _ = finSum 6 (fun k =>
          (c2 (fun p q => A p q + B p q) i k - c2 A i k) * c2 R k j) := by
        unfold mul
        rw [← finSum_sub]
        exact finSum_congr (fun k => by grind)
      _ = finSum 6 (fun k => c * (c2 B i k * c2 R k j)) :=
        finSum_congr (fun k => by rw [hrow k]; grind)
      _ = _ := by
        rw [finSum_mul_left]
        change c * mul (c2 B) (c2 R) i j = c * eye F 6 i j
        rw [hc]
  rw [normalizeCompoundMul, normalizeCompoundMul, mulAddLeft, inv] at hdiff
  have ze : eye F 6 i j = 0 := by unfold eye; rw [ite_eq_right hij]
  rw [ze, Semiring.mul_zero] at hdiff
  exact (show ∀ x y : F, x - y = 0 → x = y by intros; grind) _ _ hdiff

end GramObstructions.C42
