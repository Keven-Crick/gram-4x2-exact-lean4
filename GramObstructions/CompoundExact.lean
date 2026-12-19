-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.NoFrame
import GramObstructions.Upper42

namespace GramObstructions.C42

open Std Lean.Grind

universe u

private def appendZero {A : Type u} {g : Nat} (zero : A)
    (f : Fin g → A) (t : Fin (g + 1)) : A :=
  if h : t.val < g then f ⟨t.val, h⟩ else zero

private def padStep {F : Type u} [Field F] {g : Nat}
    (W : WeightedSkewDecomp F 4 2 g) : WeightedSkewDecomp F 4 2 (g + 1) where
  d := W.d
  C := appendZero (fun _ _ => 0) W.C
  u := appendZero (fun _ _ => 0) W.u
  v := appendZero (fun _ _ => 0) W.v
  skew_diag t r := by
    by_cases h : t.val < g
    · simpa only [appendZero, dite_eq_left h] using W.skew_diag ⟨t.val, h⟩ r
    · simp only [appendZero, dite_eq_right h]
  skew_symm t r s := by
    by_cases h : t.val < g
    · simpa only [appendZero, dite_eq_left h] using W.skew_symm ⟨t.val, h⟩ r s
    · simp only [appendZero, dite_eq_right h] <;> grind
  decomp r s r₁ r₂ c₁ c₂ := by
    let term (t : Fin (g + 1)) : F :=
      appendZero (fun _ _ => 0) W.C t r s *
        (appendZero (fun _ _ => 0) W.u t r₁ c₁ * appendZero (fun _ _ => 0) W.v t r₂ c₂ -
          appendZero (fun _ _ => 0) W.v t r₁ c₁ * appendZero (fun _ _ => 0) W.u t r₂ c₂)
    have hinit : finSum g (fun i : Fin g => term ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        finSum g (fun i => W.C i r s *
          (W.u i r₁ c₁ * W.v i r₂ c₂ - W.v i r₁ c₁ * W.u i r₂ c₂)) :=
      finSum_congr (fun i => by simp only [term, appendZero, dite_eq_left i.isLt])
    have hlast : term ⟨g, Nat.lt_succ_self g⟩ = 0 := by
      simp only [term, appendZero, dite_eq_right (Nat.lt_irrefl g), Semiring.zero_mul]
    change finSum (g + 1) term = _
    rw [finSum, hinit, hlast]
    have hW := W.decomp r s r₁ r₂ c₁ c₂
    grind

private theorem padTo {F : Type u} [Field F] {g m : Nat}
    (h : g ≤ m) (W : WeightedSkewDecomp F 4 2 g) :
    ∃ V : WeightedSkewDecomp F 4 2 m, V.d = W.d := by
  induction m with
  | zero =>
    have heq : g = 0 := by omega
    subst g
    exact ⟨W, rfl⟩
  | succ m ih =>
    by_cases heq : g = m + 1
    · subst g
      exact ⟨W, rfl⟩
    · obtain ⟨V, hV⟩ := ih (by omega)
      exact ⟨padStep V, hV⟩

/-- Ten general products suffice and are necessary over a field satisfying `Ground`. -/
theorem exactGround {F : Type u} [Field F] (ground : Ground F) :
    Nonempty (GramScheme F 4 2 10 18) ∧ ∀ g q, GramScheme F 4 2 g q → 10 ≤ g := by
  refine ⟨⟨upper42 F⟩, ?_⟩
  intro g q S
  by_cases h : 10 ≤ g
  · exact h
  exfalso
  obtain ⟨W, hd⟩ := padTo (m := 9) (by omega) S.toSkewDecomp
  have unit : ∀ i, W.d i = 1 := by
    intro i
    exact congrFun hd i
  obtain ⟨X⟩ := frame42 ground W unit
  exact noFrame ground X

/-- The field hypotheses can be supplied as finite-list avoidance and nonsquareness of `-1`. -/
theorem exactNoRoot {F : Type u} [Field F]
    (avoid : ∀ l : List F, ∃ x : F, x ∉ l) (ns : ∀ x : F, x * x ≠ -1) :
    Nonempty (GramScheme F 4 2 10 18) ∧ ∀ g q, GramScheme F 4 2 g q → 10 ≤ g := by
  have two : (2 : F) ≠ 0 := by
    intro h
    apply ns 1
    grind
  exact exactGround ⟨avoid, two, ns⟩

theorem exactOrdered {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F] :
    Nonempty (GramScheme F 4 2 10 18) ∧ ∀ g q, GramScheme F 4 2 g q → 10 ≤ g :=
  exactGround (orderedGround F)

theorem exactRat :
    Nonempty (GramScheme Rat 4 2 10 18) ∧ ∀ g q, GramScheme Rat 4 2 g q → 10 ≤ g :=
  exactGround rationalGround

#print axioms exactGround
#print axioms exactNoRoot
#print axioms exactOrdered
#print axioms exactRat

end GramObstructions.C42
