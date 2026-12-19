-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Pencil
import GramObstructions.Matching

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

def planeP (X : SatFrame F) (i : J) : J → F := fun l => block X.W 0 l (X.f i)

private theorem planePSelf (X : SatFrame F) (i : J) :
    pairing (planeP X i) (planeP X i) = 0 := by
  let x (p : I) := X.W.u (X.f i) p 0
  let y (p : I) := X.W.v (X.f i) p 0
  let minor (p q : I) := x p * y q - y p * x q
  change minor 0 1 * minor 2 3 - minor 0 2 * minor 1 3 +
    minor 0 3 * minor 1 2 + minor 1 2 * minor 0 3 -
    minor 1 3 * minor 0 2 + minor 2 3 * minor 0 1 = 0
  dsimp only [minor]
  grind

private theorem pairingSymm (x y : J → F) : pairing x y = pairing y x := by
  unfold pairing
  grind

private theorem pairingEyeZero (x : J → F)
    (h : ∀ k : J, pairing x (fun l => eye F 6 l k) = 0) :
    ∀ l : J, x l = 0 := by
  have h0 := h 5
  have h1 := h 4
  have h2 := h 3
  have h3 := h 2
  have h4 := h 1
  have h5 := h 0
  simp (disch := decide) only [pairing, eye, ite_eq_left, ite_eq_right] at h0 h1 h2 h3 h4 h5
  have cases : ∀ l : J, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by decide
  intro l
  rcases cases l with rfl | rfl | rfl | rfl | rfl | rfl <;> grind

private theorem planePPartner (X : SatFrame F) (i : J) :
    ∃ j : J, pairing (planeP X i) (planeP X j) ≠ 0 := by
  classical
  by_cases existsPartner : ∃ j : J, pairing (planeP X i) (planeP X j) ≠ 0
  · exact existsPartner
  exfalso
  have zeroPair (j : J) : pairing (planeP X i) (planeP X j) = 0 := by
    by_cases h : pairing (planeP X i) (planeP X j) = 0
    · exact h
    · exact False.elim (existsPartner ⟨j, h⟩)
  let P : Mat F 6 6 := fun l j => planeP X j l
  have hAP : mul X.A P = eye F 6 := X.leftP
  have hPA : mul P X.A = eye F 6 := flipInv hAP
  have basis (k : J) :
      (fun l => eye F 6 l k) = fun l => finSum 6 (fun j => planeP X j l * X.A j k) :=
    funext (fun l => (congrFun (congrFun hPA l) k).symm)
  have zeroBasis (k : J) : pairing (planeP X i) (fun l => eye F 6 l k) = 0 := by
    rw [basis k]
    calc
      _ = finSum 6 (fun j => pairing (planeP X i) (fun l => planeP X j l * X.A j k)) := by
        simp only [pairing, ← finSum_mul_left, ← finSum_sub, ← finSum_add]
      _ = finSum 6 (fun _ => (0 : F)) := by
        apply finSum_congr
        intro j
        have scale :
            pairing (planeP X i) (fun l => planeP X j l * X.A j k) =
              pairing (planeP X i) (planeP X j) * X.A j k := by
          unfold pairing
          grind
        rw [scale, zeroPair]
        grind
      _ = 0 := by simp only [finSum] <;> grind
  have zeroCoord := pairingEyeZero (planeP X i) zeroBasis
  have diagonal := congrFun (congrFun hAP i) i
  change finSum 6 (fun l => X.A i l * planeP X i l) = eye F 6 i i at diagonal
  simp only [zeroCoord, Semiring.mul_zero, eye, ite_true, finSum] at diagonal
  grind

theorem opposites (g : Ground F) (X : SatFrame F) :
    ∃ opp : J → J, (∀ i, opp i ≠ i) ∧ (∀ i, opp (opp i) = i) ∧
      ∀ i j, pairing (planeP X i) (planeP X j) ≠ 0 ↔ j = opp i := by
  classical
  have distinct (i j : J) (h : pairing (planeP X i) (planeP X j) ≠ 0) : i ≠ j := by
    intro same
    subst j
    exact h (planePSelf X i)
  have unique (i j k : J) (p : pairing (planeP X i) (planeP X j) ≠ 0)
      (q : pairing (planeP X i) (planeP X k) ≠ 0) : j = k :=
    matching g (planeP X) X.B (fun t => off X.W (X.f t)) (pencil X)
      i j k (distinct i j p) (distinct i k q) p q
  let opp (i : J) := Classical.choose (planePPartner X i)
  have partner (i : J) : pairing (planeP X i) (planeP X (opp i)) ≠ 0 :=
    Classical.choose_spec (planePPartner X i)
  refine ⟨opp, fun i => Ne.symm (distinct i (opp i) (partner i)), ?_, ?_⟩
  · intro i
    apply unique (opp i) (opp (opp i)) i (partner (opp i))
    rw [pairingSymm (planeP X (opp i)) (planeP X i)]
    exact partner i
  · intro i j
    constructor
    · intro h
      exact unique i j (opp i) h (partner i)
    · intro h
      rw [h]
      exact partner i

#print axioms opposites

end GramObstructions.C42
