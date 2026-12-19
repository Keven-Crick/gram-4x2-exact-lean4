-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Compound

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

/-- The coefficient of the volume form in the wedge of two bivectors. -/
def pairing (x y : J → F) : F :=
  x 0 * y 5 - x 1 * y 4 + x 2 * y 3 + x 3 * y 2 - x 4 * y 1 + x 5 * y 0

def act (A : Mat F 6 6) (v : J → F) : J → F :=
  fun i => finSum 6 (fun j => A i j * v j)

/-- Laplace expansion along the first two columns, using complementary row pairs. -/
def det4 (B : Mat F 4 4) : F :=
  pairing (fun i => c2 B i 0) (fun i => c2 B i 5)

private theorem casesJ (i : J) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  exact (show ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by decide) i

private theorem complementaryPair (B : Mat F 4 4) (i j : J) :
    pairing (fun k => c2 B k i) (fun k => c2 B k j) =
      det4 B * pairing (fun k => eye F 6 k i) (fun k => eye F 6 k j) := by
  rcases casesJ i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases casesJ j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (disch := decide) only [det4, pairing, c2, lo, hi, eye, ite_eq_left, ite_eq_right] <;> grind

private theorem pairing_sum_left (x : J → J → F) (y : J → F) :
    pairing (fun k => finSum 6 (fun i => x i k)) y =
      finSum 6 (fun i => pairing (x i) y) := by
  simp only [pairing, ← finSum_mul_right, ← finSum_sub, ← finSum_add]

private theorem pairing_sum_right (x : J → F) (y : J → J → F) :
    pairing x (fun k => finSum 6 (fun j => y j k)) =
      finSum 6 (fun j => pairing x (y j)) := by
  simp only [pairing, ← finSum_mul_left, ← finSum_sub, ← finSum_add]

private theorem pairing_act (A D : Mat F 6 6) (x y : J → F) :
    pairing (act A x) (act D y) =
      finSum 6 (fun i => finSum 6 (fun j =>
        pairing (fun k => A k i) (fun k => D k j) * (x i * y j))) := by
  unfold act
  rw [pairing_sum_left]
  apply finSum_congr
  intro i
  rw [pairing_sum_right]
  apply finSum_congr
  intro j
  unfold pairing
  grind

private theorem act_eye (x : J → F) : act (eye F 6) x = x := by
  funext k
  change finSum 6 (fun i => eye F 6 k i * x i) = x k
  rw [finSum_eq_single k (fun i => eye F 6 k i * x i)]
  · simp only [eye, ite_true, Semiring.one_mul]
  · intro i hi
    rw [eye, ite_eq_right (Ne.symm hi)]
    grind

theorem wedgePair (B : Mat F 4 4) (x y : J → F) :
    pairing (act (c2 B) x) (act (c2 B) y) = det4 B * pairing x y := by
  calc
    pairing (act (c2 B) x) (act (c2 B) y) =
        det4 B * pairing (act (eye F 6) x) (act (eye F 6) y) := by
      rw [pairing_act (c2 B) (c2 B), pairing_act (eye F 6) (eye F 6), ← finSum_mul_left]
      apply finSum_congr
      intro i
      rw [← finSum_mul_left]
      apply finSum_congr
      intro j
      rw [complementaryPair]
      exact Semiring.mul_assoc _ _ _
    _ = _ := by rw [act_eye x, act_eye y]

end GramObstructions.C42
