-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.WedgePair
import GramObstructions.Partner

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

private theorem matchingPairingScale (a b : F) (x y : J → F) :
    pairing (fun l => a * x l) (fun l => b * y l) = (a * b) * pairing x y := by
  unfold pairing
  grind

/-- Each row has at most one distinct partner with nonzero wedge pairing. -/
theorem matching (g : Ground F) (P Tdual : J → J → F) (D : J → Mat F 4 4)
    (pencil : ∀ i j : J, i ≠ j → ∃ w : J → F, ∀ (s : F) (r : J),
      act (c2 (fun p q => D i p q + s * D j p q)) (Tdual r) =
        fun l => ((if i = r then 1 else 0) + s * w r +
          s * s * (if j = r then 1 else 0)) * P r l)
    (i j k : J) (ij : i ≠ j) (ik : i ≠ k)
    (p : pairing (P i) (P j) ≠ 0) (q : pairing (P i) (P k) ≠ 0) : j = k := by
  let A : Mat F 6 6 := fun x y => pairing (P x) (P y)
  let B : Mat F 6 6 := fun x y => pairing (Tdual x) (Tdual y)
  let M (v : J) (s : F) : Mat F 4 4 := fun x y => D i x y + s * D v x y
  let coeff (v : J) (w : J → F) (s : F) (r : J) : F :=
    (if i = r then 1 else 0) + s * w r + s * s * (if v = r then 1 else 0)
  have line (v : J) (w : J → F)
      (hw : ∀ (s : F) (r : J),
        act (c2 (M v s)) (Tdual r) = fun l => coeff v w s r * P r l)
      (s : F) (r : J) :
      (coeff v w s i * coeff v w s r) * A i r = det4 (M v s) * B i r := by
    change (coeff v w s i * coeff v w s r) * pairing (P i) (P r) =
      det4 (M v s) * pairing (Tdual i) (Tdual r)
    rw [← matchingPairingScale, ← hw s i, ← hw s r]
    exact wedgePair (M v s) (Tdual i) (Tdual r)
  have leftCoeff (v : J) (iv : i ≠ v) (w : J → F) (s : F) :
      coeff v w s i = 1 + w i * s := by
    simp only [coeff, ite_true, ite_eq_right (Ne.symm iv)]
    grind
  have rightCoeff (v : J) (iv : i ≠ v) (w : J → F) (s : F) :
      coeff v w s v = s * s + w v * s := by
    simp only [coeff, ite_eq_right iv, ite_true]
    grind
  have otherCoeff (v r : J) (ir : i ≠ r) (vr : v ≠ r) (w : J → F) (s : F) :
      coeff v w s r = w r * s := by
    simp only [coeff, ite_eq_right ir, ite_eq_right vr]
    grind
  refine partnerUnique g A B i j k p q ?_ ?_
  · obtain ⟨w, hw⟩ := pencil i k ik
    refine ⟨w i, w k, fun s => ⟨det4 (M k s), ?_⟩⟩
    simpa only [leftCoeff k ik, rightCoeff k ik] using line k w hw s k
  · intro jk
    obtain ⟨w, hw⟩ := pencil i j ij
    refine ⟨w i, w j, w k, fun s => ⟨det4 (M j s), ?_, ?_⟩⟩
    · simpa only [leftCoeff j ij, rightCoeff j ij] using line j w hw s j
    · simpa only [leftCoeff j ij, otherCoeff j k ik jk] using line j w hw s k

end GramObstructions.C42
