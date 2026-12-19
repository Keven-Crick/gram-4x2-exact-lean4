-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.EdgeNormal
import GramObstructions.EdgeCut

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem edgeProjection {F : Type u} [Field F] (X : SatFrame F)
    (L E R : Mat F 4 4) (h : mul L E = eye F 4) (n : I → F) :
    let P : Mat F 6 9 := fun i t => act (c2 L) (block X.W 0 · t) i
    let d : Mat F 9 4 := fun t i => n i * mul (mul L (off X.W t)) R i i
    ∃ C : Mat F 9 6, mul P C = eye F 6 ∧
      ∀ i j, finSum 9 (fun t => d t i * C t j) = 0 := by
  intro P d
  refine ⟨mul (coeff X.W) (c2 E), ?_, ?_⟩
  · change mul (mul (c2 L) (block X.W 0)) (mul (coeff X.W) (c2 E)) = eye F 6
    rw [← mul_assoc (mul (c2 L) (block X.W 0)) (coeff X.W) (c2 E),
      mul_assoc (c2 L) (block X.W 0) (coeff X.W), diagonal X.W X.unit 0, mul_eye]
    funext i j
    have axis := congrFun (undo6 L E h (fun k => eye F 6 k j)) i
    change mul (c2 L) (mul (c2 E) (eye F 6)) i j = eye F 6 i j at axis
    rw [mul_eye] at axis
    exact axis
  · let D : Mat F 4 9 := fun i t => d t i
    have killed : mul D (coeff X.W) = (fun _ _ => 0) := by
      funext i k
      change finSum 9 (fun t =>
        (n i * mul (mul L (off X.W t)) R i i) * coeff X.W t k) = 0
      have expand (t : T) :
          (n i * mul (mul L (off X.W t)) R i i) * coeff X.W t k =
            finSum 4 (fun q => finSum 4 (fun p =>
              (n i * L i p * R q i) * (coeff X.W t k * off X.W t p q))) := by
        unfold mul
        rw [← finSum_mul_left, ← finSum_mul_right]
        apply finSum_congr
        intro q
        rw [← finSum_mul_right, ← finSum_mul_left, ← finSum_mul_right]
        exact finSum_congr (fun p => by grind)
      rw [finSum_congr expand, finSum_comm 9 4]
      refine (finSum_congr (g := fun _ => 0) ?_).trans (finSum_zero 4)
      intro q
      rw [finSum_comm 9 4]
      refine (finSum_congr (g := fun _ => 0) ?_).trans (finSum_zero 4)
      intro p
      rw [finSum_mul_left, offZero X.W p q k]
      exact Semiring.mul_zero _
    intro i j
    change mul D (mul (coeff X.W) (c2 E)) i j = 0
    rw [← mul_assoc, killed]
    change finSum 6 (fun k => (0 : F) * c2 E k j) = 0
    simp only [Semiring.zero_mul, finSum_zero]

#print axioms edgeProjection

end GramObstructions.C42
