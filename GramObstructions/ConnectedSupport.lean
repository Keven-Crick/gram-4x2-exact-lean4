-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Transport
import GramObstructions.EdgeProjection
import GramObstructions.EdgeProduct

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem connectedSupport {F : Type u} [Field F] (X : SatFrame F)
    (L E R B : Mat F 4 4) (f : J → J) (hLE : mul L E = eye F 4)
    (inv : mul B R = eye F 4) (sur : ∀ j, ∃ i, f i = j)
    (axis : ∀ i, OnAxis (act (c2 L) (planeP X (f i))) i)
    (diag : ∀ t p q, p ≠ q → mul (mul L (off X.W t)) R p q = 0)
    (n : I → F) (hn : ∀ i, n i ≠ 0) (s : J → F) (ns : ∀ e, s e ≠ 0)
    (pos : ∀ e i, n i * mul (mul L (off X.W (X.f (f e)))) R i i =
      s e * ((if i = lo e then 1 else 0) - (if i = hi e then 1 else 0))) :
    let good : J → Prop := fun e => ∀ j, j ≠ e →
      act (c2 L) (block X.W 1 · (X.f (f e))) j = 0
    ∀ v : I → F, (∀ e, good e → v (lo e) = v (hi e)) → ∀ i j, v i = v j := by
  classical
  intro good v constant
  let selected (e : J) : T := X.f (f e)
  let P : Mat F 6 9 := fun j t => act (c2 L) (block X.W 0 · t) j
  let Q : Mat F 6 9 := fun j t => act (c2 L) (block X.W 1 · t) j
  let d : Mat F 9 4 := fun t i => n i * mul (mul L (off X.W t)) R i i
  let aEdge (e : J) : F := P e (selected e) / s e
  have axisSelected (e : J) : OnAxis (fun j => P j (selected e)) e := axis e
  have cancelRight {x y z : F} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
    have h' := congrArg (· * z⁻¹) h
    simpa only [Semiring.mul_assoc, Field.mul_inv_cancel hz, Semiring.mul_one] using h'
  have scaledEdge (e : J) : aEdge e * s e = P e (selected e) := by
    have hs := ns e
    dsimp [aEdge]
    grind
  have nzEdge (e : J) : aEdge e ≠ 0 := by
    intro hz
    have h := scaledEdge e
    rw [hz, Semiring.zero_mul] at h
    exact (axisSelected e).1 h.symm
  obtain ⟨C, span, kernel⟩ := edgeProjection X L E R hLE n
  refine edgeCut P C d aEdge nzEdge good span kernel ?_ v constant
  intro t
  obtain ⟨e, b, a, hd, hp, hdiff⟩ := transport X L R f sur t
  have pScale (j : J) : P j t = a * P j (selected e) := hp j
  have pDiff (j : J) : P j t - Q j t = b * (P j (selected e) - Q j (selected e)) :=
    hdiff j
  have dScale (i : I) : d t i = (b * s e) *
      ((if i = lo e then 1 else 0) - (if i = hi e then 1 else 0)) := by
    change n i * mul (mul L (off X.W t)) R i i = _
    rw [hd i]
    rw [← Semiring.mul_assoc, show n i * b = b * n i by grind, Semiring.mul_assoc,
      pos e i, ← Semiring.mul_assoc]
  refine ⟨e, b * s e, dScale, ?_, ?_⟩
  · intro j hj
    rw [pScale, show P j (selected e) = 0 from (axisSelected e).2 j hj, Semiring.mul_zero]
  · intro notGood
    let H : Mat F 4 4 := fun i p => (n i)⁻¹ * mul L (fun k j => B j k) p i
    let W (j : J) : F := wedge (H (lo e)) (H (hi e)) j
    have selectedProduct (j : J) :
        P e (selected e) * Q j (selected e) = -(s e * s e) * W j :=
      edgeProduct X L R B inv n hn (selected e) e (s e) (diag (selected e)) (pos e) j
    have tProduct (j : J) :
        P e t * Q j t = -((b * s e) * (b * s e)) * W j :=
      edgeProduct X L R B inv n hn t e (b * s e) (diag t) dScale j
    have target : aEdge e * (b * s e) = b * P e (selected e) := by
      calc
        aEdge e * (b * s e) = b * (aEdge e * s e) := by grind
        _ = b * P e (selected e) := by rw [scaledEdge]
    rw [target]
    by_cases hb : b = 0
    · have hq : Q e t = P e t := by
        have h := pDiff e
        rw [hb, Semiring.zero_mul] at h
        grind
      have square : P e t * P e t = 0 := by
        have h := tProduct e
        rw [hq, hb] at h
        grind
      have hz : P e t = 0 := by
        by_cases h : P e t = 0
        · exact h
        · exact cancelRight h (square.trans (Semiring.zero_mul _).symm)
      rw [hb, Semiring.zero_mul]
      exact hz
    · have witness : ∃ j : J, j ≠ e ∧ Q j (selected e) ≠ 0 := by
        apply Classical.byContradiction
        intro noWitness
        apply notGood
        change ∀ j, j ≠ e → Q j (selected e) = 0
        intro j hj
        exact Classical.byContradiction (fun hq => noWitness ⟨j, hj, hq⟩)
      obtain ⟨j, hj, hq⟩ := witness
      have hjZero : P j (selected e) = 0 := (axisSelected e).2 j hj
      have qScale : Q j t = b * Q j (selected e) := by
        have h := pDiff j
        rw [pScale j, hjZero, Semiring.mul_zero] at h
        grind
      have products : (a * b) * (P e (selected e) * Q j (selected e)) =
          (b * b) * (P e (selected e) * Q j (selected e)) := by
        calc
          _ = P e t * Q j t := by rw [pScale e, qScale]; grind
          _ = -((b * s e) * (b * s e)) * W j := tProduct j
          _ = (b * b) * (-(s e * s e) * W j) := by grind
          _ = _ := by rw [selectedProduct]
      have hProd : P e (selected e) * Q j (selected e) ≠ 0 := by
        intro hz
        exact (axisSelected e).1 (cancelRight hq (hz.trans (Semiring.zero_mul _).symm))
      have hab : a * b = b * b := cancelRight hProd products
      rw [pScale e, cancelRight hb hab]

#print axioms connectedSupport

end GramObstructions.C42
