import GramObstructions.Compound

namespace GramObstructions.C42

open Std Lean.Grind

theorem diagPolar {F : Type u} [Field F] (A : Mat F 4 4)
    (h : ∀ i j : J, i ≠ j →
      c2 (fun p q => A p q + eye F 4 p q) i j = c2 A i j) :
    ∀ p q : I, p ≠ q → A p q = 0 := by
  have addZero (x : F) : x + 0 = x := by grind
  have indices (i : I) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have bound := i.isLt
    have values : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases values with v | v | v | v
    · exact Or.inl (Fin.ext v)
    · exact Or.inr (Or.inl (Fin.ext v))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext v)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext v)))
  intro p q hpq
  -- In each case the row and column pairs share exactly one index.
  rcases indices p with rfl | rfl | rfl | rfl <;>
    rcases indices q with rfl | rfl | rfl | rfl <;> try contradiction
  · have minor := h 1 3 (by decide)
    change (A 0 1 + 0) * (A 2 2 + 1) - (A 2 1 + 0) * (A 0 2 + 0) =
      A 0 1 * A 2 2 - A 2 1 * A 0 2 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 0 3 (by decide)
    change (A 0 1 + 0) * (A 1 2 + 0) - (A 1 1 + 1) * (A 0 2 + 0) =
      A 0 1 * A 1 2 - A 1 1 * A 0 2 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 0 4 (by decide)
    change (A 0 1 + 0) * (A 1 3 + 0) - (A 1 1 + 1) * (A 0 3 + 0) =
      A 0 1 * A 1 3 - A 1 1 * A 0 3 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 3 1 (by decide)
    change (A 1 0 + 0) * (A 2 2 + 1) - (A 2 0 + 0) * (A 1 2 + 0) =
      A 1 0 * A 2 2 - A 2 0 * A 1 2 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 0 1 (by decide)
    change (A 0 0 + 1) * (A 1 2 + 0) - (A 1 0 + 0) * (A 0 2 + 0) =
      A 0 0 * A 1 2 - A 1 0 * A 0 2 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 0 2 (by decide)
    change (A 0 0 + 1) * (A 1 3 + 0) - (A 1 0 + 0) * (A 0 3 + 0) =
      A 0 0 * A 1 3 - A 1 0 * A 0 3 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 3 0 (by decide)
    change (A 1 0 + 0) * (A 2 1 + 0) - (A 2 0 + 0) * (A 1 1 + 1) =
      A 1 0 * A 2 1 - A 2 0 * A 1 1 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 1 0 (by decide)
    change (A 0 0 + 1) * (A 2 1 + 0) - (A 2 0 + 0) * (A 0 1 + 0) =
      A 0 0 * A 2 1 - A 2 0 * A 0 1 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 1 2 (by decide)
    change (A 0 0 + 1) * (A 2 3 + 0) - (A 2 0 + 0) * (A 0 3 + 0) =
      A 0 0 * A 2 3 - A 2 0 * A 0 3 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 4 0 (by decide)
    change (A 1 0 + 0) * (A 3 1 + 0) - (A 3 0 + 0) * (A 1 1 + 1) =
      A 1 0 * A 3 1 - A 3 0 * A 1 1 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 2 0 (by decide)
    change (A 0 0 + 1) * (A 3 1 + 0) - (A 3 0 + 0) * (A 0 1 + 0) =
      A 0 0 * A 3 1 - A 3 0 * A 0 1 at minor
    simp only [addZero] at minor
    grind
  · have minor := h 2 1 (by decide)
    change (A 0 0 + 1) * (A 3 2 + 0) - (A 3 0 + 0) * (A 0 2 + 0) =
      A 0 0 * A 3 2 - A 3 0 * A 0 2 at minor
    simp only [addZero] at minor
    grind

end GramObstructions.C42
