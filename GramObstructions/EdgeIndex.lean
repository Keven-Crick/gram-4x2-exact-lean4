-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Compound

namespace GramObstructions.C42

private theorem edgeIndexCases : ∀ i : J,
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide

private theorem edgeIndexUnusedTwo : ∀ b : J,
    ∃ c : J, c ≠ 0 ∧ c ≠ b := by decide

private theorem edgeIndexUnusedFour : ∀ b c d : J,
    ∃ e : J, e ≠ 0 ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem edgeIndexCovers : ∀ b c d e g j : J,
    b ≠ 0 ∧ c ≠ 0 ∧ c ≠ b ∧ d ≠ 0 ∧ d ≠ b ∧ d ≠ c ∧
    e ≠ 0 ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧
    g ≠ 0 ∧ g ≠ b ∧ g ≠ c ∧ g ≠ d ∧ g ≠ e →
    j = 0 ∨ j = b ∨ j = c ∨ j = d ∨ j = e ∨ j = g := by decide

theorem edgeIndex (opp : J → J) (no : ∀ i, opp i ≠ i)
    (inv : ∀ i, opp (opp i) = i) :
    ∃ f : J → J, (∀ i j, f i = f j → i = j) ∧
      (∀ j, ∃ i, f i = j) ∧ ∀ i : J, opp (f i) = f ⟨5 - i.val, by omega⟩ := by
  let b := opp 0
  obtain ⟨c, hc0, hcb⟩ := edgeIndexUnusedTwo b
  let d := opp c
  obtain ⟨e, he0, heb, hec, hed⟩ := edgeIndexUnusedFour b c d
  let g := opp e
  have bPair : opp b = 0 := inv 0
  have dPair : opp d = c := inv c
  have mateNe {x y : J} (h : x ≠ opp y) : opp x ≠ y := by
    intro eq
    exact h (by simpa only [inv] using congrArg opp eq)
  have hb0 : b ≠ 0 := no 0
  have hd0 : d ≠ 0 := mateNe hcb
  have hdb : d ≠ b := mateNe (by simpa only [bPair] using hc0)
  have hdc : d ≠ c := no c
  have hg0 : g ≠ 0 := mateNe heb
  have hgb : g ≠ b := mateNe (by simpa only [bPair] using he0)
  have hgc : g ≠ c := mateNe hed
  have hgd : g ≠ d := mateNe (by simpa only [dPair] using hec)
  have hge : g ≠ e := no e
  -- In edge order 01, 02, 03, 12, 13, 23, opposites have indices summing to five.
  let f (i : J) : J :=
    if i = 0 then 0 else if i = 1 then c else if i = 2 then e else
    if i = 3 then g else if i = 4 then d else b
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j h
    rcases edgeIndexCases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases edgeIndexCases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | simp (disch := decide) only [f, ite_eq_left, ite_eq_right] at h
        first
        | exact False.elim (by contradiction)
        | exact False.elim (by
            have rev := h.symm
            contradiction)
  · intro j
    rcases edgeIndexCovers b c d e g j
      ⟨hb0, hc0, hcb, hd0, hdb, hdc, he0, heb, hec, hed, hg0, hgb, hgc, hgd, hge⟩
      with h | h | h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨5, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨4, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
  · intro i
    rcases edgeIndexCases i with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact inv e
    · exact inv c
    · exact inv 0

#print axioms edgeIndex

end GramObstructions.C42
