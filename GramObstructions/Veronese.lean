-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Compound

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

/-- The quadratic monomials in the order 00, 01, 02, 11, 12, 22. -/
def mon (z : Fin 3 → F) (k : J) : F :=
  match k.val with
  | 0 => z 0 * z 0
  | 1 => z 0 * z 1
  | 2 => z 0 * z 2
  | 3 => z 1 * z 1
  | 4 => z 1 * z 2
  | _ => z 2 * z 2

theorem liftMinor (U : Mat F 9 3) (B : T → Mat F 4 4)
    (h : ∀ p q, ∃ z : Fin 3 → F, ∀ r, B r p q = finSum 3 (fun i => U r i * z i))
    (i j : J) : ∃ v : J → F, ∀ r, c2 (B r) i j = finSum 6 (fun k => mon (U r) k * v k) := by
  obtain ⟨a, ha⟩ := h (lo i) (lo j)
  obtain ⟨b, hb⟩ := h (hi i) (hi j)
  obtain ⟨c, hc⟩ := h (hi i) (lo j)
  obtain ⟨d, hd⟩ := h (lo i) (hi j)
  let e (s t : Fin 3) : F := a s * b t - c s * d t
  let v (k : J) : F :=
    match k.val with
    | 0 => e 0 0
    | 1 => e 0 1 + e 1 0
    | 2 => e 0 2 + e 2 0
    | 3 => e 1 1
    | 4 => e 1 2 + e 2 1
    | _ => e 2 2
  refine ⟨v, ?_⟩
  intro r
  unfold c2
  rw [ha r, hb r, hc r, hd r]
  simp only [finSum]
  let x := U r 0
  let y := U r 1
  let z := U r 2
  change
    (0 + x * a 0 + y * a 1 + z * a 2) * (0 + x * b 0 + y * b 1 + z * b 2) -
      (0 + x * c 0 + y * c 1 + z * c 2) * (0 + x * d 0 + y * d 1 + z * d 2) =
    0 + x * x * e 0 0 + x * y * (e 0 1 + e 1 0) + x * z * (e 0 2 + e 2 0) +
      y * y * e 1 1 + y * z * (e 1 2 + e 2 1) + z * z * e 2 2
  dsimp only [e]
  grind

theorem monProportional (x y : Fin 3 → F) (a : F)
    (h : ∀ i, mon x i = a * mon y i) : ∃ b : F, ∀ i, x i = b * y i := by
  have indices : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have h00 : x 0 * x 0 = a * (y 0 * y 0) := h 0
  have h01 : x 0 * x 1 = a * (y 0 * y 1) := h 1
  have h02 : x 0 * x 2 = a * (y 0 * y 2) := h 2
  have h11 : x 1 * x 1 = a * (y 1 * y 1) := h 3
  have h12 : x 1 * x 2 = a * (y 1 * y 2) := h 4
  have h22 : x 2 * x 2 = a * (y 2 * y 2) := h 5
  have comm (s t : F) : s * t = t * s := by grind
  have cross (i j : Fin 3) : x i * x j = a * (y i * y j) := by
    rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl
    · exact h00
    · exact h01
    · exact h02
    · rw [comm (x 1) (x 0), comm (y 1) (y 0)]
      exact h01
    · exact h11
    · exact h12
    · rw [comm (x 2) (x 0), comm (y 2) (y 0)]
      exact h02
    · rw [comm (x 2) (x 1), comm (y 2) (y 1)]
      exact h12
    · exact h22
  by_cases hx : ∃ p, x p ≠ 0
  · obtain ⟨p, hp⟩ := hx
    have cancel (s t : F) (he : x p * s = x p * t) : s = t := by
      have hh := congrArg (fun q => (x p)⁻¹ * q) he
      change (x p)⁻¹ * (x p * s) = (x p)⁻¹ * (x p * t) at hh
      simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel hp, Semiring.one_mul] using hh
    have hyp : y p ≠ 0 := by
      intro hy
      have hs := cross p p
      rw [hy, Semiring.zero_mul, Semiring.mul_zero] at hs
      exact hp (cancel (x p) 0 (hs.trans (Semiring.mul_zero (x p)).symm))
    refine ⟨x p * (y p)⁻¹, ?_⟩
    intro i
    have he : x i * y p = x p * y i := by
      apply cancel
      calc
        x p * (x i * y p) = (x p * x i) * y p := by grind
        _ = (a * (y p * y i)) * y p := by rw [cross p i]
        _ = (a * (y p * y p)) * y i := by grind
        _ = (x p * x p) * y i := by rw [← cross p p]
        _ = x p * (x p * y i) := by grind
    calc
      x i = (x i * y p) * (y p)⁻¹ := by
        rw [Semiring.mul_assoc, Field.mul_inv_cancel hyp, Semiring.mul_one]
      _ = (x p * (y p)⁻¹) * y i := by rw [he]; grind
  · refine ⟨0, ?_⟩
    intro i
    rw [Semiring.zero_mul]
    exact Classical.byContradiction (fun hi => hx ⟨i, hi⟩)

end GramObstructions.C42
