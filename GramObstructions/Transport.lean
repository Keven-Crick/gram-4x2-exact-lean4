-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Directions
import GramObstructions.EdgeNormal

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem transport {F : Type u} [Field F] (X : SatFrame F)
    (L R : Mat F 4 4) (f : J → J) (sur : ∀ j, ∃ i, f i = j) (t : T) :
    ∃ (e : J) (b a : F),
      (∀ i, mul (mul L (off X.W t)) R i i =
        b * mul (mul L (off X.W (X.f (f e)))) R i i) ∧
      (∀ j, act (c2 L) (block X.W 0 · t) j =
        a * act (c2 L) (block X.W 0 · (X.f (f e))) j) ∧
      (∀ j, act (c2 L) (block X.W 0 · t) j - act (c2 L) (block X.W 1 · t) j =
        b * (act (c2 L) (block X.W 0 · (X.f (f e))) j -
          act (c2 L) (block X.W 1 · (X.f (f e))) j)) := by
  obtain ⟨r, b, hb, a, ha⟩ := directions X t
  obtain ⟨e, he⟩ := sur r
  let P := block X.W 0
  let Q := block X.W 1
  have scaleParam (v : T → F) (z : Fin 3 → F)
      (hz : ∀ s, v s = finSum 3 (fun k => X.U s k * z k)) :
      v t = b * v (X.f r) := by
    rw [hz t, hz (X.f r), ← finSum_mul_left]
    exact finSum_congr (fun k => by rw [hb k, Semiring.mul_assoc])
  have diff (k : J) : P k t - Q k t = b * (P k (X.f r) - Q k (X.f r)) := by
    have hker (l : J) :
        finSum 9 (fun s => coeff X.W s l * (P k s - Q k s)) = 0 := by
      have hp : finSum 9 (fun s => P k s * coeff X.W s l) = eye F 6 k l :=
        congrFun (congrFun (diagonal X.W X.unit 0) k) l
      have hq : finSum 9 (fun s => Q k s * coeff X.W s l) = eye F 6 k l :=
        congrFun (congrFun (diagonal X.W X.unit 1) k) l
      rw [finSum_congr (g := fun s => P k s * coeff X.W s l -
        Q k s * coeff X.W s l) (fun s => by grind), finSum_sub, hp, hq]
      grind
    obtain ⟨z, hz⟩ := X.parametrizes (fun s => P k s - Q k s) hker
    exact scaleParam _ z hz
  have scaleAct (v w : J → F) (c : F) (h : ∀ k, v k = c * w k) (j : J) :
      act (c2 L) v j = c * act (c2 L) w j := by
    unfold act
    rw [← finSum_mul_left]
    exact finSum_congr (fun k => by rw [h k]; grind)
  have actDiff (s : T) (j : J) :
      act (c2 L) (P · s) j - act (c2 L) (Q · s) j =
        act (c2 L) (fun k => P k s - Q k s) j := by
    unfold act
    rw [← finSum_sub]
    exact finSum_congr (fun k => by grind)
  refine ⟨e, b, a, ?_⟩
  rw [he]
  refine ⟨?_, fun j => scaleAct _ _ a ha j, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := diagParam X L R i
    exact scaleParam _ z hz
  · intro j
    change act (c2 L) (P · t) j - act (c2 L) (Q · t) j =
      b * (act (c2 L) (P · (X.f r)) j - act (c2 L) (Q · (X.f r)) j)
    rw [actDiff t j, actDiff (X.f r) j]
    exact scaleAct _ _ b diff j

#print axioms transport

end GramObstructions.C42
