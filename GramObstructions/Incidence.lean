-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.FirstFrame
import GramObstructions.SecondFrame
import GramObstructions.EdgeIndex
import GramObstructions.Opposites

namespace GramObstructions.C42

open Std Lean.Grind

private def oppositeEdge (i : J) : J := ⟨5 - i.val, by omega⟩

private def swapMiddle (i : J) : J :=
  if i = 2 then 3 else if i = 3 then 2 else i

private theorem swapMiddleInv : ∀ i, swapMiddle (swapMiddle i) = i := by
  decide

private theorem incidenceCases : ∀ i : J,
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  decide

private theorem mv4Mul {F : Type u} [Field F] (A B : Mat F 4 4) (x : I → F) :
    mv4 (mul A B) x = mv4 A (mv4 B x) := by
  let col : Mat F 4 1 := fun i _ => x i
  funext i
  change mul (mul A B) col i 0 = mul A (mul B col) i 0
  rw [mul_assoc]

private theorem incidenceAxisZero {F : Type u} [Field F] {v w : J → F} {i : J}
    (axis : OnAxis v i) (h : pairing v w = 0) : w (oppositeEdge i) = 0 :=
  (pairingAxis v w i axis).mp h

private theorem incidencePairZero {F : Type u} [Field F] {a b : J → F} {i j : J}
    (h : pairing a b ≠ 0 ↔ j = oppositeEdge i) (hne : j ≠ oppositeEdge i) :
    pairing a b = 0 := by
  by_cases hz : pairing a b = 0
  · exact hz
  · exact (hne (h.mp hz)).elim

theorem incidence {F : Type u} [Field F] (g : Ground F) (X : SatFrame F) :
    ∃ (L E : Mat F 4 4) (f : J → J), mul L E = eye F 4 ∧
      (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j) ∧
      ∀ i, OnAxis (act (c2 L) (planeP X (f i))) i := by
  obtain ⟨opp, noFixed, oppInv, oppPair⟩ := opposites g X
  obtain ⟨f, fInj, fSurj, fOpp⟩ := edgeIndex opp noFixed oppInv
  let x (i : J) (a : I) := X.W.u (X.f (f i)) a 0
  let y (i : J) (a : I) := X.W.v (X.f (f i)) a 0
  let p (i : J) := planeP X (f i)
  have pWedge (i : J) : p i = wedge (x i) (y i) := rfl
  have pPair (i j : J) : pairing (p i) (p j) ≠ 0 ↔ j = oppositeEdge i := by
    change pairing (planeP X (f i)) (planeP X (f j)) ≠ 0 ↔ j = oppositeEdge i
    rw [oppPair, fOpp i]
    exact ⟨fInj j (oppositeEdge i), congrArg f⟩
  have p05 := (pPair 0 5).mpr rfl
  rw [pWedge 0, pWedge 5] at p05
  obtain ⟨A, B, hAB, a0, a5⟩ := firstFrame (x 0) (y 0) (x 5) (y 5) p05
  let v (i : J) := act (c2 A) (p i)
  have v0 : OnAxis (v 0) 0 := a0
  have v5 : OnAxis (v 5) 5 := a5
  have vPair (i j : J) : pairing (v i) (v j) ≠ 0 ↔ j = oppositeEdge i :=
    (preservePair A B hAB (p i) (p j)).trans (pPair i j)
  have vZero (i j : J) (h : j ≠ oppositeEdge i) : pairing (v i) (v j) = 0 :=
    incidencePairZero (vPair i j) h
  have v1zero : v 1 0 = 0 := incidenceAxisZero v5 (vZero 5 1 (by decide))
  have v1five : v 1 5 = 0 := incidenceAxisZero v0 (vZero 0 1 (by decide))
  have v4zero : v 4 0 = 0 := incidenceAxisZero v5 (vZero 5 4 (by decide))
  have v4five : v 4 5 = 0 := incidenceAxisZero v0 (vZero 0 4 (by decide))
  obtain ⟨C, D, hCD, b1, b4, keep0, keep5⟩ :=
    secondFrame g.two (v 1) (v 4) (vZero 1 1 (by decide)) (vZero 4 4 (by decide))
      ((vPair 1 4).mpr rfl) v1zero v1five v4zero v4five
  let w (i : J) := act (c2 C) (v i)
  have w0 : OnAxis (w 0) 0 := keep0 (v 0) v0
  have w1 : OnAxis (w 1) 1 := b1
  have w4 : OnAxis (w 4) 4 := b4
  have w5 : OnAxis (w 5) 5 := keep5 (v 5) v5
  have wPair (i j : J) : pairing (w i) (w j) ≠ 0 ↔ j = oppositeEdge i :=
    (preservePair C D hCD (v i) (v j)).trans (vPair i j)
  have wZero (i j : J) (h : j ≠ oppositeEdge i) : pairing (w i) (w j) = 0 :=
    incidencePairZero (wPair i j) h
  have support (i : J) (hi2 : i ≠ 2) (hi3 : i ≠ 3) : w 2 i = 0 ∧ w 3 i = 0 := by
    rcases incidenceCases i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨incidenceAxisZero w5 (wZero 5 2 (by decide)),
        incidenceAxisZero w5 (wZero 5 3 (by decide))⟩
    · exact ⟨incidenceAxisZero w4 (wZero 4 2 (by decide)),
        incidenceAxisZero w4 (wZero 4 3 (by decide))⟩
    · exact (hi2 rfl).elim
    · exact (hi3 rfl).elim
    · exact ⟨incidenceAxisZero w1 (wZero 1 2 (by decide)),
        incidenceAxisZero w1 (wZero 1 3 (by decide))⟩
    · exact ⟨incidenceAxisZero w0 (wZero 0 2 (by decide)),
        incidenceAxisZero w0 (wZero 0 3 (by decide))⟩
  have last := lastPair g.two (w 2) (w 3) (wZero 2 2 (by decide))
    (wZero 3 3 (by decide)) ((wPair 2 3).mpr rfl) support
  have combined (i : J) : act (c2 (mul C A)) (p i) = w i := by
    change act (c2 (mul C A)) (p i) = act (c2 C) (act (c2 A) (p i))
    rw [pWedge i, wedgeMap (mul C A), wedgeMap A, wedgeMap C, mv4Mul, mv4Mul]
  have inverse : mul (mul C A) (mul B D) = eye F 4 := by
    funext i j
    let d : I → F := fun k => D k j
    change mv4 (mul C A) (mv4 B d) i = eye F 4 i j
    rw [mv4Mul, undo4 A B hAB]
    exact congrFun (congrFun hCD i) j
  rcases last with ⟨w2, w3⟩ | ⟨w2, w3⟩
  · refine ⟨mul C A, mul B D, f, inverse, fInj, fSurj, ?_⟩
    intro i
    change OnAxis (act (c2 (mul C A)) (p i)) i
    rw [combined]
    rcases incidenceCases i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact w0
    · exact w1
    · exact w2
    · exact w3
    · exact w4
    · exact w5
  · refine ⟨mul C A, mul B D, fun i => f (swapMiddle i), inverse, ?_, ?_, ?_⟩
    · intro i j h
      have hs := fInj (swapMiddle i) (swapMiddle j) h
      simpa only [swapMiddleInv] using congrArg swapMiddle hs
    · intro j
      obtain ⟨i, hi⟩ := fSurj j
      exact ⟨swapMiddle i, by dsimp only; rw [swapMiddleInv, hi]⟩
    · intro i
      change OnAxis (act (c2 (mul C A)) (p (swapMiddle i))) i
      rw [combined]
      rcases incidenceCases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact w0
      · exact w1
      · exact w3
      · exact w2
      · exact w4
      · exact w5

#print axioms incidence

end GramObstructions.C42
