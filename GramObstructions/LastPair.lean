-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.WedgePair

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

def OnAxis (v : J → F) (i : J) : Prop :=
  v i ≠ 0 ∧ ∀ j, j ≠ i → v j = 0

theorem pairingAxis (x y : J → F) (i : J) (h : OnAxis x i) :
    pairing x y = 0 ↔ y ⟨5 - i.val, by omega⟩ = 0 := by
  obtain ⟨hn, hz⟩ := h
  have casesJ : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
    decide
  rcases casesJ i with rfl | rfl | rfl | rfl | rfl | rfl
  · change pairing x y = 0 ↔ y 5 = 0
    simp (disch := decide) only [pairing, hz, Semiring.zero_mul] <;> grind
  · change pairing x y = 0 ↔ y 4 = 0
    simp (disch := decide) only [pairing, hz, Semiring.zero_mul] <;> grind
  · change pairing x y = 0 ↔ y 3 = 0
    simp (disch := decide) only [pairing, hz, Semiring.zero_mul] <;> grind
  · change pairing x y = 0 ↔ y 2 = 0
    simp (disch := decide) only [pairing, hz, Semiring.zero_mul] <;> grind
  · change pairing x y = 0 ↔ y 1 = 0
    simp (disch := decide) only [pairing, hz, Semiring.zero_mul] <;> grind
  · change pairing x y = 0 ↔ y 0 = 0
    simp (disch := decide) only [pairing, hz, Semiring.zero_mul] <;> grind

theorem lastPair (two : (2 : F) ≠ 0) (p q : J → F)
    (hp : pairing p p = 0) (hq : pairing q q = 0) (hn : pairing p q ≠ 0)
    (hz : ∀ i : J, i ≠ 2 → i ≠ 3 → p i = 0 ∧ q i = 0) :
    (OnAxis p 2 ∧ OnAxis q 3) ∨ (OnAxis p 3 ∧ OnAxis q 2) := by
  have pz (i : J) (h2 : i ≠ 2) (h3 : i ≠ 3) : p i = 0 := (hz i h2 h3).1
  have qz (i : J) (h2 : i ≠ 2) (h3 : i ≠ 3) : q i = 0 := (hz i h2 h3).2
  simp (disch := decide) only [pairing, pz, qz, Semiring.zero_mul] at hp hq hn
  have pp : (2 : F) * (p 2 * p 3) = 0 := by grind
  have qq : (2 : F) * (q 2 * q 3) = 0 := by grind
  have axisTwo (v : J → F) (hv : ∀ i : J, i ≠ 2 → i ≠ 3 → v i = 0)
      (h2 : v 2 ≠ 0) (h3 : v 3 = 0) : OnAxis v 2 := by
    refine ⟨h2, fun i hi => ?_⟩
    by_cases e : i = 3
    · simpa only [e] using h3
    · exact hv i hi e
  have axisThree (v : J → F) (hv : ∀ i : J, i ≠ 2 → i ≠ 3 → v i = 0)
      (h2 : v 2 = 0) (h3 : v 3 ≠ 0) : OnAxis v 3 := by
    refine ⟨h3, fun i hi => ?_⟩
    by_cases e : i = 2
    · simpa only [e] using h2
    · exact hv i e hi
  by_cases p2 : p 2 = 0
  · have p3 : p 3 ≠ 0 := by grind
    have q2 : q 2 ≠ 0 := by grind
    have q3 : q 3 = 0 := by grind
    exact Or.inr ⟨axisThree p pz p2 p3, axisTwo q qz q2 q3⟩
  · have p3 : p 3 = 0 := by grind
    have q3 : q 3 ≠ 0 := by grind
    have q2 : q 2 = 0 := by grind
    exact Or.inl ⟨axisTwo p pz p2 p3, axisThree q qz q2 q3⟩

#print axioms pairingAxis
#print axioms lastPair

end GramObstructions.C42
