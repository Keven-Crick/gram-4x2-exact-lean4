-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.RowDirections
import GramObstructions.Normalize
import GramObstructions.Reference

namespace GramObstructions.C42

open Std Lean.Grind

theorem simultaneous {F : Type u} [Field F] (g : Ground F) (X : SatFrame F) :
    ∃ (L E R B : Mat F 4 4) (f : J → J), mul L E = eye F 4 ∧
      mul B R = eye F 4 ∧ (∀ i j, f i = f j → i = j) ∧
      (∀ j, ∃ i, f i = j) ∧
      (∀ i, OnAxis (act (c2 L) (planeP X (f i))) i) ∧
      ∀ t p q, p ≠ q → mul (mul L (off X.W t)) R p q = 0 := by
  obtain ⟨L, E, f, hLE, inj, sur, axis⟩ := incidence g X
  obtain ⟨i, j, s, Ninv, _, hNinv⟩ := reference g X
  obtain ⟨D, sample, linear, law⟩ := spaceLaw X
  let z : Fin 3 → F := fun k => X.U (X.f i) k + s * X.U (X.f j) k
  let N := D z
  have hN : mul N Ninv = eye F 4 := by
    change mul (D (fun k => X.U (X.f i) k + s * X.U (X.f j) k)) Ninv = eye F 4
    rw [linear, sample, sample]
    exact hNinv
  let B := mul L N
  let R := mul Ninv E
  have hBR : mul B R = eye F 4 := by
    change mul (mul L N) (mul Ninv E) = eye F 4
    rw [mul_assoc L N, ← mul_assoc N Ninv, hN, eye_mul, hLE]
  let Q : Mat F 6 6 := fun k l => block X.W 1 l (X.f (f k))
  have rows (w : Fin 3 → F) (k : J) :
      ∃ c : F, ∀ l, c2 (mul L (D w)) k l = c * Q k l :=
    rowDirections X L f inj sur axis (D w) (law w) k
  have nonzero (k : J) (b : F) (hb : ∀ l, c2 B k l = b * Q k l) : b ≠ 0 := by
    intro hz
    let v := act (c2 L) (planeP X (f k))
    have same := congrFun (undo6 B R hBR v) k
    have zero : act (c2 B) (act (c2 R) v) k = 0 := by
      unfold act
      calc
        _ = finSum 6 (fun _ => (0 : F)) := by
          apply finSum_congr
          intro l
          rw [hb l, hz, Semiring.zero_mul, Semiring.zero_mul]
        _ = 0 := finSum_zero 6
    exact (axis k).1 (same.symm.trans zero)
  refine ⟨L, E, R, B, f, hLE, hBR, inj, sur, axis, ?_⟩
  intro t
  let A := mul L (off X.W t)
  let w : Fin 3 → F := fun k => X.U t k + 1 * z k
  have hw : mul L (D w) = fun p q => A p q + B p q := by
    have hDw : D w = fun p q => off X.W t p q + N p q := by
      change D (fun k => X.U t k + 1 * z k) = _
      rw [linear, sample]
      simp only [Semiring.one_mul, N]
    rw [hDw]
    funext p q
    change finSum 4 (fun k => L p k * (off X.W t k q + N k q)) =
      finSum 4 (fun k => L p k * off X.W t k q) + finSum 4 (fun k => L p k * N k q)
    rw [← finSum_add]
    exact finSum_congr (fun k => by grind)
  apply normalize A B R hBR
  intro k
  obtain ⟨a, ha⟩ := rows (X.U t) k
  obtain ⟨b, hb⟩ := rows z k
  obtain ⟨d, hd⟩ := rows w k
  rw [sample] at ha
  rw [hw] at hd
  have hcancel : b⁻¹ * b = 1 := Field.inv_mul_cancel (nonzero k b hb)
  refine ⟨(d - a) * b⁻¹, ?_⟩
  intro l
  rw [hd l, show c2 A k l = a * Q k l from ha l,
    show c2 B k l = b * Q k l from hb l]
  calc
    _ = (d - a) * Q k l := by grind
    _ = ((d - a) * (b⁻¹ * b)) * Q k l := by rw [hcancel, Semiring.mul_one]
    _ = _ := by grind

#print axioms simultaneous

end GramObstructions.C42
