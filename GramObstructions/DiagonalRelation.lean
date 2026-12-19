-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Frame42

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem diagParam {F : Type u} [Field F] (X : SatFrame F)
    (L R : Mat F 4 4) (i : I) :
    ∃ z : Fin 3 → F, ∀ t,
      mul (mul L (off X.W t)) R i i = finSum 3 (fun k => X.U t k * z k) := by
  apply X.parametrizes (fun t => mul (mul L (off X.W t)) R i i)
  intro j
  have expand (t : T) :
      coeff X.W t j * mul (mul L (off X.W t)) R i i =
        finSum 4 (fun q => finSum 4 (fun p =>
          (L i p * R q i) * (coeff X.W t j * off X.W t p q))) := by
    unfold mul
    rw [← finSum_mul_left]
    apply finSum_congr
    intro q
    rw [← finSum_mul_right, ← finSum_mul_left]
    exact finSum_congr (fun p => by grind)
  rw [finSum_congr expand, finSum_comm 9 4]
  refine (finSum_congr (g := fun _ => 0) ?_).trans (finSum_zero 4)
  intro q
  rw [finSum_comm 9 4]
  refine (finSum_congr (g := fun _ => 0) ?_).trans (finSum_zero 4)
  intro p
  rw [finSum_mul_left, offZero X.W p q j]
  exact Semiring.mul_zero _

theorem diagonalRelation {F : Type u} [Field F] (X : SatFrame F)
    (L R : Mat F 4 4) :
    ∃ n : I → F, (∃ i, n i ≠ 0) ∧ ∀ t,
      finSum 4 (fun i => n i * mul (mul L (off X.W t)) R i i) = 0 := by
  let z (i : I) : Fin 3 → F := Classical.choose (diagParam X L R i)
  have hz (i : I) (t : T) :
      mul (mul L (off X.W t)) R i i = finSum 3 (fun k => X.U t k * z i k) :=
    Classical.choose_spec (diagParam X L R i) t
  obtain ⟨n, hn, hker⟩ :=
    homogeneous_system_nontrivial_kernel (show 3 < 4 by decide) (fun k i => z i k)
  refine ⟨n, hn, ?_⟩
  intro t
  have expand (i : I) :
      n i * mul (mul L (off X.W t)) R i i =
        finSum 3 (fun k => X.U t k * (z i k * n i)) := by
    rw [hz i t, ← finSum_mul_left]
    exact finSum_congr (fun k => by grind)
  rw [finSum_congr expand, finSum_comm 4 3]
  refine (finSum_congr (g := fun _ => 0) ?_).trans (finSum_zero 3)
  intro k
  rw [finSum_mul_left, hker k]
  exact Semiring.mul_zero _

#print axioms diagParam
#print axioms diagonalRelation

end GramObstructions.C42
