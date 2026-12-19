-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.WedgePair

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

private def frameVolume (E : Mat F 4 4) : F :=
  pairing (wedge (fun i => E i 0) (fun i => E i 1))
    (wedge (fun i => E i 2) (fun i => E i 3))

/-- Entry `i, k` of the adjugate is the determinant with column `i` replaced
by the `k`-th unit vector. -/
private def frameAdjugate (E : Mat F 4 4) : Mat F 4 4 :=
  fun i k => frameVolume (fun r c => if c = i then eye F 4 r k else E r c)

private theorem frameIndexCases (i : Fin 4) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i

private theorem frameSumFour (f : Fin 4 → F) :
    finSum 4 f = f 0 + f 1 + f 2 + f 3 := by
  change 0 + f 0 + f 1 + f 2 + f 3 = _
  grind

set_option maxHeartbeats 2000000 in
private theorem frameAdjugate_mul (E : Mat F 4 4) (i j : Fin 4) :
    mul (frameAdjugate E) E i j = frameVolume E * eye F 4 i j := by
  change finSum 4 (fun k => frameAdjugate E i k * E k j) = _
  rw [frameSumFour]
  rcases frameIndexCases i with rfl | rfl | rfl | rfl <;>
    rcases frameIndexCases j with rfl | rfl | rfl | rfl
  all_goals
    simp (disch := decide) only [frameAdjugate, frameVolume, pairing, wedge,
      lo, hi, eye, ite_eq_left, ite_eq_right] <;> grind

/-- A nonzero complementary wedge pairing gives a left inverse for the frame. -/
theorem frameBasis (E : Mat F 4 4)
    (h : pairing (wedge (fun i => E i 0) (fun i => E i 1))
      (wedge (fun i => E i 2) (fun i => E i 3)) ≠ 0) :
    ∃ L : Mat F 4 4, mul L E = eye F 4 := by
  have hV : frameVolume E ≠ 0 := h
  refine ⟨fun i k => (frameVolume E)⁻¹ * frameAdjugate E i k, ?_⟩
  funext i j
  calc
    _ = (frameVolume E)⁻¹ * mul (frameAdjugate E) E i j := by
      change finSum 4 (fun k => ((frameVolume E)⁻¹ * frameAdjugate E i k) * E k j) =
        (frameVolume E)⁻¹ * finSum 4 (fun k => frameAdjugate E i k * E k j)
      rw [← finSum_mul_left]
      exact finSum_congr (fun k => Semiring.mul_assoc _ _ _)
    _ = eye F 4 i j := by
      rw [frameAdjugate_mul, ← Semiring.mul_assoc, Field.inv_mul_cancel hV, Semiring.one_mul]

end GramObstructions.C42
