-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.FrameBasis
import GramObstructions.ExteriorMap
import GramObstructions.SplitPlane
import GramObstructions.LastPair

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

private theorem columnWedge (E : Mat F 4 4) (k : J) :
    (fun i => c2 E i k) = wedge (fun i => E i (lo k)) (fun i => E i (hi k)) := by
  funext i
  simp only [c2, wedge]
  grind

private theorem actOnAxis (A : Mat F 6 6) (w : J → F) (k : J)
    (hz : ∀ j, j ≠ k → w j = 0) (i : J) :
    act A w i = A i k * w k := by
  unfold act
  apply finSum_eq_single
  intro j hj
  rw [hz j hj, Semiring.mul_zero]

/-- Every vector on a preserved compound axis has a preimage on that axis. -/
private theorem undoAxis (L E : Mat F 4 4) (hLE : mul L E = eye F 4) (k : J)
    (hcol : OnAxis (fun i => c2 E i k) k) (w : J → F) (hw : OnAxis w k) :
    OnAxis (act (c2 L) w) k := by
  let z : J → F := fun j => if j = k then (c2 E k k)⁻¹ * w k else 0
  have hz : ∀ j, j ≠ k → z j = 0 := by
    intro j hj
    simp only [z, ite_eq_right hj]
  have hzk : c2 E k k * z k = w k := by
    simp only [z, ite_true]
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel hcol.1, Semiring.one_mul]
  have himage : act (c2 E) z = w := by
    funext j
    rw [actOnAxis (c2 E) z k hz j]
    by_cases hj : j = k
    · subst j
      exact hzk
    · have hzero : c2 E j k = 0 := hcol.2 j hj
      rw [hzero, hw.2 j hj, Semiring.zero_mul]
  rw [← himage, undo6 L E hLE z]
  refine ⟨?_, hz⟩
  intro hzero
  apply hw.1
  rw [← hzk, hzero, Semiring.mul_zero]

theorem secondFrame {F : Type u} [Field F] (two : (2 : F) ≠ 0)
    (p q : J → F) (hp : pairing p p = 0) (hq : pairing q q = 0)
    (hn : pairing p q ≠ 0) (hp0 : p 0 = 0) (hp5 : p 5 = 0)
    (hq0 : q 0 = 0) (hq5 : q 5 = 0) :
    ∃ L E : Mat F 4 4, mul L E = eye F 4 ∧
      OnAxis (act (c2 L) p) 1 ∧ OnAxis (act (c2 L) q) 4 ∧
      (∀ w : J → F, OnAxis w 0 → OnAxis (act (c2 L) w) 0) ∧
      (∀ w : J → F, OnAxis w 5 → OnAxis (act (c2 L) w) 5) := by
  obtain ⟨x, y, hx2, hx3, hy0, hy1, hxy⟩ := splitPlane two p hp hp0 hp5
  obtain ⟨a, b, ha2, ha3, hb0, hb1, hab⟩ := splitPlane two q hq hq0 hq5
  let E : Mat F 4 4 := fun i j =>
    if j = 0 then x i else if j = 1 then a i else if j = 2 then y i else b i
  let d := wedge x a 0
  let e := wedge y b 5
  have hfactor : pairing p q = -(d * e) := by
    rw [← hxy, ← hab,
      pairing_splitPlane x y a b hx2 hx3 hy0 hy1 ha2 ha3 hb0 hb1]
    simp only [d, e, wedge, show lo 0 = 0 from rfl, show hi 0 = 1 from rfl,
      show lo 5 = 2 from rfl, show hi 5 = 3 from rfl] <;> grind
  have hde : d * e ≠ 0 := by
    intro hz
    apply hn
    rw [hfactor, hz]
    grind
  have hd : d ≠ 0 := by
    intro hz
    exact hde (by rw [hz, Semiring.zero_mul])
  have he : e ≠ 0 := by
    intro hz
    exact hde (by rw [hz, Semiring.mul_zero])
  have casesJ : ∀ i : J, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    decide
  have hxa : OnAxis (wedge x a) 0 := by
    refine ⟨hd, ?_⟩
    intro i hne
    rcases casesJ i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    all_goals
      simp (disch := decide) only [wedge, lo, hi, ite_eq_left, ite_eq_right,
        hx2, hx3, ha2, ha3] <;> grind
  have hyb : OnAxis (wedge y b) 5 := by
    refine ⟨he, ?_⟩
    intro i hne
    rcases casesJ i with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact (hne rfl).elim
      | simp (disch := decide) only [wedge, lo, hi, ite_eq_left, ite_eq_right,
          hy0, hy1, hb0, hb1] <;> grind
  have hvol : pairing (wedge x a) (wedge y b) ≠ 0 := by
    have hvolEq : pairing (wedge x a) (wedge y b) = d * e := by
      simp (disch := decide) only [pairing, hxa.2, hyb.2, d, e] <;> grind
    rw [hvolEq]
    exact hde
  obtain ⟨L, hLE⟩ := frameBasis E (by exact hvol)
  have hc0 : (fun i => c2 E i 0) = wedge x a := columnWedge E 0
  have hc1 : (fun i => c2 E i 1) = p := (columnWedge E 1).trans hxy
  have hc4 : (fun i => c2 E i 4) = q := (columnWedge E 4).trans hab
  have hc5 : (fun i => c2 E i 5) = wedge y b := columnWedge E 5
  have undoBasis (k : J) : OnAxis (act (c2 L) (fun i => c2 E i k)) k := by
    let z : J → F := fun j => if j = k then 1 else 0
    have hz : ∀ j, j ≠ k → z j = 0 := by
      intro j hj
      simp only [z, ite_eq_right hj]
    have himage : act (c2 E) z = (fun i => c2 E i k) := by
      funext i
      rw [actOnAxis (c2 E) z k hz i]
      simp only [z, ite_true, Semiring.mul_one]
    rw [← himage, undo6 L E hLE z]
    exact ⟨by simp only [z, ite_true]; grind, hz⟩
  refine ⟨L, E, hLE, ?_, ?_, undoAxis L E hLE 0 ?_, undoAxis L E hLE 5 ?_⟩
  · rw [← hc1]
    exact undoBasis 1
  · rw [← hc4]
    exact undoBasis 4
  · rw [hc0]
    exact hxa
  · rw [hc5]
    exact hyb

#print axioms secondFrame

end GramObstructions.C42
