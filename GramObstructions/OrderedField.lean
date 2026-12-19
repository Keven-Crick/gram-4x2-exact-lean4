import GramObstructions.LinearAlgebra
namespace GramObstructions.C42
open Std Lean.Grind
structure Ground (F : Type u) [Field F] : Prop where
  avoid : ∀ l : List F, ∃ x : F, x ∉ l
  two : (2 : F) ≠ 0
  ns : ∀ x : F, x*x ≠ -1

variable {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem aboveList (l : List F) : ∃ x : F, ∀ y ∈ l, y < x := by
  have one : (0 : F) < 1 := OrderedRing.zero_lt_one
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨x,hx⟩ := ih
    rcases LinearOrder.trichotomy a x with h|h|h
    · refine ⟨x,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e|e
      · subst y; exact h
      · exact hx y e
    · refine ⟨a+1,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e|e
      · grind
      · have := hx y e; grind
    · refine ⟨a+1,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e|e
      · grind
      · have := hx y e; grind

theorem orderedGround (K : Type u) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] : Ground K := by
  have one : (0 : K) < 1 := OrderedRing.zero_lt_one
  constructor
  · intro l
    obtain ⟨x,h⟩ := aboveList l
    exact ⟨x,fun hx => by have := h x hx; grind⟩
  · grind
  · intro x
    have := sq_nonneg x
    grind

theorem rationalGround : Ground Rat := orderedGround Rat
end GramObstructions.C42
