-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.FrameBasis
import GramObstructions.Opposites

namespace GramObstructions.C42

open Std Lean.Grind

/-- An opposite pair supplies a mixed off-block with a right inverse. -/
theorem reference {F : Type u} [Field F] (g : Ground F) (X : SatFrame F) :
    ∃ (i j : J) (s : F) (R : Mat F 4 4), i ≠ j ∧
      mul (fun p q => off X.W (X.f i) p q + s * off X.W (X.f j) p q) R =
        eye F 4 := by
  obtain ⟨opp, noFixed, _, oppositePair⟩ := opposites g X
  let i : J := 0
  let j : J := opp i
  have ij : i ≠ j := Ne.symm (noFixed i)
  have hp : pairing (planeP X i) (planeP X j) ≠ 0 :=
    (oppositePair i j).2 rfl
  obtain ⟨w, hw⟩ := pencil X i j ij
  let M (s : F) : Mat F 4 4 :=
    fun p q => off X.W (X.f i) p q + s * off X.W (X.f j) p q
  let Q : F := pairing (X.B i) (X.B j)
  have left (s : F) :
      act (c2 (M s)) (X.B i) = fun l => (1 + w i * s) * planeP X i l := by
    rw [show act (c2 (M s)) (X.B i) = _ from hw s i]
    funext l
    simp only [ite_true, ite_eq_right (Ne.symm ij), planeP]
    grind
  have right (s : F) :
      act (c2 (M s)) (X.B j) = fun l => (s * s + w j * s) * planeP X j l := by
    rw [show act (c2 (M s)) (X.B j) = _ from hw s j]
    funext l
    simp only [ite_eq_right ij, ite_true, planeP]
    grind
  have scalePair (a b : F) (x y : J → F) :
      pairing (fun l => a * x l) (fun l => b * y l) = (a * b) * pairing x y := by
    unfold pairing
    grind
  have line (s : F) :
      (1 + w i * s) * (s * s + w j * s) * pairing (planeP X i) (planeP X j) =
        det4 (M s) * Q := by
    calc
      _ = pairing (act (c2 (M s)) (X.B i)) (act (c2 (M s)) (X.B j)) := by
        rw [left s, right s, scalePair]
      _ = _ := wedgePair (M s) (X.B i) (X.B j)
  obtain ⟨s, d, hd, hQ, hdLine⟩ :=
    partnerExists g (w i) (w j) (pairing (planeP X i) (planeP X j)) Q hp
      (fun s => ⟨det4 (M s), line s⟩)
  have same := congrArg (fun z : F => z * Q⁻¹) ((line s).symm.trans hdLine)
  change (det4 (M s) * Q) * Q⁻¹ = (d * Q) * Q⁻¹ at same
  have cancelQ : Q * Q⁻¹ = 1 := by
    calc
      Q * Q⁻¹ = Q⁻¹ * Q := by grind
      _ = 1 := Field.inv_mul_cancel hQ
  rw [Semiring.mul_assoc, Semiring.mul_assoc, cancelQ, Semiring.mul_one,
    Semiring.mul_one] at same
  have hdet : det4 (M s) ≠ 0 := fun hz => hd (same.symm.trans hz)
  have minorColumns (E : Mat F 4 4) :
      (fun l => c2 E l 0) = wedge (fun p => E p 0) (fun p => E p 1) ∧
      (fun l => c2 E l 5) = wedge (fun p => E p 2) (fun p => E p 3) := by
    constructor
    · funext l
      change E (lo l) 0 * E (hi l) 1 - E (hi l) 0 * E (lo l) 1 =
        E (lo l) 0 * E (hi l) 1 - E (lo l) 1 * E (hi l) 0
      grind
    · funext l
      change E (lo l) 2 * E (hi l) 3 - E (hi l) 2 * E (lo l) 3 =
        E (lo l) 2 * E (hi l) 3 - E (lo l) 3 * E (hi l) 2
      grind
  have hVolume :
      pairing (wedge (fun p => M s p 0) (fun p => M s p 1))
        (wedge (fun p => M s p 2) (fun p => M s p 3)) ≠ 0 := by
    rw [← (minorColumns (M s)).1, ← (minorColumns (M s)).2]
    exact hdet
  obtain ⟨R, hR⟩ := frameBasis (M s) hVolume
  exact ⟨i, j, s, R, ij, flipInv hR⟩

#print axioms reference

end GramObstructions.C42
