-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.WedgePair

namespace GramObstructions.C42

open Std Lean.Grind

private theorem splitPlane_cancel {F : Type u} [Field F] {s t : F}
    (hs : s ≠ 0) (h : s * t = 0) : t = 0 := by
  have hc := congrArg (fun z => s⁻¹ * z) h
  change s⁻¹ * (s * t) = s⁻¹ * 0 at hc
  rwa [← Semiring.mul_assoc, Field.inv_mul_cancel hs, Semiring.one_mul,
    Semiring.mul_zero] at hc

theorem splitPlane {F : Type u} [Field F] (two : (2 : F) ≠ 0)
    (p : J → F) (zero : pairing p p = 0) (a : p 0 = 0) (b : p 5 = 0) :
    ∃ x y : I → F, x 2 = 0 ∧ x 3 = 0 ∧ y 0 = 0 ∧ y 1 = 0 ∧ wedge x y = p := by
  have hdouble : (2 : F) * (p 1 * p 4 - p 2 * p 3) = 0 := by
    rw [pairing, a, b] at zero
    grind
  have hdet : p 1 * p 4 = p 2 * p 3 := by
    have hz := splitPlane_cancel two hdouble
    grind
  have hfactor :
      ∃ s t l r : F, s * l = p 1 ∧ s * r = p 2 ∧ t * l = p 3 ∧ t * r = p 4 := by
    by_cases h₁ : p 1 = 0
    · by_cases h₂ : p 2 = 0
      · refine ⟨0, 1, p 3, p 4, ?_, ?_, ?_, ?_⟩ <;>
          simp only [Semiring.zero_mul, Semiring.one_mul, h₁, h₂]
      · have h₃ : p 3 = 0 := splitPlane_cancel h₂ (by
          rw [h₁, Semiring.zero_mul] at hdet
          exact hdet.symm)
        refine ⟨p 2, p 4, 0, 1, ?_, ?_, ?_, ?_⟩ <;>
          simp only [Semiring.mul_zero, Semiring.mul_one, h₁, h₃]
    · refine ⟨p 1, p 3, 1, (p 1)⁻¹ * p 2, Semiring.mul_one _, ?_,
        Semiring.mul_one _, ?_⟩
      · rw [← Semiring.mul_assoc, Field.mul_inv_cancel h₁, Semiring.one_mul]
      · calc
          p 3 * ((p 1)⁻¹ * p 2) = (p 1)⁻¹ * (p 2 * p 3) := by grind
          _ = p 4 := by
            rw [← hdet, ← Semiring.mul_assoc, Field.inv_mul_cancel h₁, Semiring.one_mul]
  obtain ⟨s, t, l, r, hsl, hsr, htl, htr⟩ := hfactor
  let x : I → F := fun i => if i = 0 then s else if i = 1 then t else 0
  let y : I → F := fun i => if i = 2 then l else if i = 3 then r else 0
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · funext i
    have hiCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 :=
      (show ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by decide) i
    rcases hiCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [wedge, lo, hi, x, y, ite_eq_left, ite_eq_right,
        Semiring.zero_mul, Semiring.mul_zero, a, b, hsl, hsr, htl, htr] <;> grind

theorem pairing_splitPlane {F : Type u} [Field F] (x y u v : I → F)
    (hx₂ : x 2 = 0) (hx₃ : x 3 = 0) (hy₀ : y 0 = 0) (hy₁ : y 1 = 0)
    (hu₂ : u 2 = 0) (hu₃ : u 3 = 0) (hv₀ : v 0 = 0) (hv₁ : v 1 = 0) :
    pairing (wedge x y) (wedge u v) =
      -(x 0 * u 1 - x 1 * u 0) * (y 2 * v 3 - y 3 * v 2) := by
  simp (disch := decide) only [pairing, wedge, lo, hi, ite_eq_left, ite_eq_right,
    hx₂, hx₃, hy₀, hy₁, hu₂, hu₃, hv₀, hv₁] <;> grind

end GramObstructions.C42
