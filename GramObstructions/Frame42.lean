-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Mixing
import GramObstructions.OrderedField
import GramObstructions.ThreeSpace
import GramObstructions.Veronese
import GramObstructions.Saturation

namespace GramObstructions.C42

open Std Lean.Grind

universe u

structure SatFrame (F : Type u) [Field F] where
  W : WeightedSkewDecomp F 4 2 9
  unit : ∀ i, W.d i = 1
  U : Mat F 9 3
  parametrizes : ∀ v : Fin 9 → F,
    (∀ j, finSum 9 (fun r => coeff W r j * v r) = 0) →
    ∃ z : Fin 3 → F, ∀ r, v r = finSum 3 (fun i => U r i * z i)
  f : J → T
  A : Mat F 6 6
  B : Mat F 6 6
  L : Mat F 6 6
  leftP : mul A (fun i j => block W 0 i (f j)) = eye F 6
  leftQ : mul B (fun i j => block W 1 i (f j)) = eye F 6
  leftM : mul L (fun i j => mon (U (f j)) i) = eye F 6

private def upperPairs : List (I × I) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private theorem upperCases : ∀ p q : I,
    p = q ∨ (p, q) ∈ upperPairs ∨ (q, p) ∈ upperPairs := by decide

private theorem upperIndex : ∀ p q : I,
    (p, q) ∈ upperPairs → ∃ i : J, lo i = p ∧ hi i = q := by decide

private theorem blockNonzero {F : Type u} [Field F]
    (W : WeightedSkewDecomp F 4 2 9) (a : Fin 2) (t : T) :
    (∃ i, block W a i t ≠ 0) ↔
      (∃ p q, W.u t p a * W.v t q a - W.v t p a * W.u t q a ≠ 0) := by
  let e (p q : I) := W.u t p a * W.v t q a - W.v t p a * W.u t q a
  change (∃ i : J, e (lo i) (hi i) ≠ 0) ↔ ∃ p q : I, e p q ≠ 0
  constructor
  · rintro ⟨i, h⟩
    exact ⟨lo i, hi i, h⟩
  · rintro ⟨p, q, h⟩
    rcases upperCases p q with rfl | hpq | hqp
    · exact False.elim (h (by dsimp only [e]; grind))
    · obtain ⟨i, hLo, hHi⟩ := upperIndex p q hpq
      exact ⟨i, by simpa only [hLo, hHi] using h⟩
    · obtain ⟨i, hLo, hHi⟩ := upperIndex q p hqp
      refine ⟨i, ?_⟩
      rw [hLo, hHi]
      intro hzero
      apply h
      have hskew : e p q = -(e q p) := by
        dsimp only [e]
        grind
      rw [hskew, hzero]
      grind

theorem frame42 {F : Type u} [Field F] (ground : Ground F)
    (W : WeightedSkewDecomp F 4 2 9) (unit : ∀ i, W.d i = 1) :
    Nonempty (SatFrame F) := by
  obtain ⟨V, hUnit, hMix⟩ := mix ground.avoid ground.ns W unit
  obtain ⟨U, hParam⟩ := threeSpace V hUnit
  have nz (t : T) : (∃ i, block V 0 i t ≠ 0) ↔ (∃ j, block V 1 j t ≠ 0) :=
    (blockNonzero V 0 t).trans ((hMix t).trans (blockNonzero V 1 t).symm)
  have offSpan (p q : I) : ∃ z : Fin 3 → F, ∀ r,
      off V r p q = finSum 3 (fun i => U r i * z i) :=
    hParam (fun r => off V r p q) (offZero V p q)
  have quad (i j : J) : ∃ v : J → F, ∀ r,
      block V 0 i r * block V 1 j r = finSum 6 (fun k => mon (U r) k * v k) := by
    obtain ⟨v, hv⟩ := liftMinor U (off V) offSpan i j
    exact ⟨v, fun r => (blocks V r i j).symm.trans (hv r)⟩
  obtain ⟨f, A, B, L, leftP, leftQ, leftM⟩ :=
    saturate (block V 0) (block V 1) (fun k r => mon (U r) k) (coeff V)
      (diagonal V hUnit 0) (diagonal V hUnit 1) nz quad
  exact ⟨⟨V, hUnit, U, hParam, f, A, B, L, leftP, leftQ, leftM⟩⟩

#print axioms frame42

end GramObstructions.C42
