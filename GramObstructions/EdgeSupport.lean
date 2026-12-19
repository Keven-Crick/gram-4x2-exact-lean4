-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Simultaneous

namespace GramObstructions.C42

open Std Lean.Grind

private theorem edgeSupportCompoundMul {F : Type u} [Field F] (A D : Mat F 4 4) :
    mul (c2 A) (c2 D) = c2 (mul A D) := by
  funext i j
  let x : I → F := fun r => D r (lo j)
  let y : I → F := fun r => D r (hi j)
  have column (M : Mat F 4 4) (k : J) :
      c2 M k j = wedge (fun r => M r (lo j)) (fun r => M r (hi j)) k := by
    unfold c2 wedge
    grind
  have hcol : (fun k => c2 D k j) = wedge x y := funext (column D)
  change act (c2 A) (fun k => c2 D k j) i = c2 (mul A D) i j
  rw [hcol, wedgeMap]
  exact (column (mul A D) i).symm

private theorem extraEdge : ∀ (e : J) (i : I), i ≠ lo e → i ≠ hi e →
    ∃ k : J, k ≠ e ∧
      ((lo k = i ∧ hi k = lo e) ∨ (lo k = lo e ∧ hi k = i)) := by
  decide

private theorem edgeSupportMulNeZero {F : Type u} [Field F] {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro hz
  have hcancel := congrArg (· * y⁻¹) hz
  rw [Semiring.mul_assoc, Field.mul_inv_cancel hy, Semiring.mul_one,
    Semiring.zero_mul] at hcancel
  exact hx hcancel

theorem edgeSupport {F : Type u} [Field F] (X : SatFrame F)
    (L R B : Mat F 4 4) (inv : mul B R = eye F 4) (t : T) (e : J)
    (axis : OnAxis (act (c2 L) (block X.W 0 · t)) e)
    (nz : ∃ j, block X.W 1 j t ≠ 0)
    (diag : ∀ i j, i ≠ j → mul (mul L (off X.W t)) R i j = 0) :
    ∀ i, mul (mul L (off X.W t)) R i i ≠ 0 ↔ i = lo e ∨ i = hi e := by
  let D := mul (mul L (off X.W t)) R
  have hDiag (i j : I) (hij : i ≠ j) : D i j = 0 := diag i j hij
  let P : J → F := act (c2 L) (block X.W 0 · t)
  let Q : J → F := (block X.W 1 · t)
  let Rt : Mat F 4 4 := fun i j => R j i
  let Bt : Mat F 4 4 := fun i j => B j i
  let V := act (c2 Rt) Q
  have hInv : mul Bt Rt = eye F 4 := by
    funext i j
    calc
      mul Bt Rt i j = mul R B j i := finSum_congr (fun k => by
        change B k i * R j k = R j k * B k i
        grind)
      _ = eye F 4 i j := by rw [flipInv inv]; simp only [eye, eq_comm]
  have hTranspose (k j : J) : c2 Rt j k = c2 R k j := by
    unfold c2 Rt
    grind
  have hLeft (i j : J) : c2 (mul L (off X.W t)) i j = P i * Q j := by
    rw [← edgeSupportCompoundMul]
    change finSum 6 (fun k => c2 L i k * c2 (off X.W t) k j) =
      finSum 6 (fun k => c2 L i k * block X.W 0 k t) * Q j
    rw [← finSum_mul_right]
    apply finSum_congr
    intro k
    rw [blocks]
    exact (Semiring.mul_assoc _ _ _).symm
  have hFactor (i j : J) : c2 D i j = P i * V j := by
    change c2 (mul (mul L (off X.W t)) R) i j = P i * V j
    rw [← edgeSupportCompoundMul]
    change finSum 6 (fun k => c2 (mul L (off X.W t)) i k * c2 R k j) =
      P i * finSum 6 (fun k => c2 Rt j k * Q k)
    rw [← finSum_mul_left]
    apply finSum_congr
    intro k
    rw [hLeft, hTranspose]
    grind
  have hOff (i j : J) (hij : i ≠ j) : c2 D i j = 0 := by
    have h₁ : D (lo i) (lo j) * D (hi i) (hi j) = 0 := by
      by_cases h : lo i = lo j
      · have hh : hi i ≠ hi j := fun hh => hij ((edges i j).1.mp ⟨h, hh⟩)
        rw [hDiag _ _ hh, Semiring.mul_zero]
      · rw [hDiag _ _ h, Semiring.zero_mul]
    have h₂ : D (hi i) (lo j) * D (lo i) (hi j) = 0 := by
      by_cases h : hi i = lo j
      · have hh : lo i ≠ hi j := fun hh => (edges i j).2 ⟨hh, h⟩
        rw [hDiag _ _ hh, Semiring.mul_zero]
      · rw [hDiag _ _ h, Semiring.zero_mul]
    unfold c2
    rw [h₁, h₂]
    grind
  have hV : V e ≠ 0 := by
    intro hz
    have allZero (j : J) : V j = 0 := by
      by_cases hj : j = e
      · exact hj.symm ▸ hz
      · have hprod := hOff e j (Ne.symm hj)
        rw [hFactor] at hprod
        by_cases hn : V j = 0
        · exact hn
        · exact False.elim (edgeSupportMulNeZero axis.1 hn hprod)
    obtain ⟨j, hj⟩ := nz
    apply hj
    calc
      Q j = act (c2 Bt) V j := (congrFun (undo6 Bt Rt hInv Q) j).symm
      _ = 0 := by
        unfold act
        simp only [allZero, Semiring.mul_zero, finSum_zero]
  have endpointsDistinct : ∀ k : J, lo k ≠ hi k := by decide
  have hMinor (k : J) : c2 D k k = D (lo k) (lo k) * D (hi k) (hi k) := by
    unfold c2
    rw [hDiag _ _ (endpointsDistinct k), Semiring.mul_zero]
    grind
  have hEdge : D (lo e) (lo e) * D (hi e) (hi e) ≠ 0 := by
    rw [← hMinor, hFactor]
    exact edgeSupportMulNeZero axis.1 hV
  have hlo : D (lo e) (lo e) ≠ 0 := by
    intro hz
    apply hEdge
    rw [hz, Semiring.zero_mul]
  have hhi : D (hi e) (hi e) ≠ 0 := by
    intro hz
    apply hEdge
    rw [hz, Semiring.mul_zero]
  intro i
  change D i i ≠ 0 ↔ i = lo e ∨ i = hi e
  constructor
  · intro hn
    by_cases hil : i = lo e
    · exact Or.inl hil
    by_cases hih : i = hi e
    · exact Or.inr hih
    obtain ⟨k, hk, ends⟩ := extraEdge e i hil hih
    have hz : D (lo k) (lo k) * D (hi k) (hi k) = 0 := by
      rw [← hMinor, hFactor, (show P k = 0 from axis.2 k hk), Semiring.zero_mul]
    rcases ends with ⟨hl, hh⟩ | ⟨hl, hh⟩
    · rw [hl, hh] at hz
      exact False.elim (edgeSupportMulNeZero hn hlo hz)
    · rw [hl, hh] at hz
      exact False.elim (edgeSupportMulNeZero hlo hn hz)
  · rintro (rfl | rfl)
    · exact hlo
    · exact hhi

#print axioms edgeSupport

end GramObstructions.C42
