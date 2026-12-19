-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.EdgeNormal

namespace GramObstructions.C42

open Std Lean.Grind

universe u

private theorem edgeProductCompoundMul {F : Type u} [Field F] (A D : Mat F 4 4) :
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

theorem edgeProduct {F : Type u} [Field F] (X : SatFrame F)
    (L R B : Mat F 4 4) (inv : mul B R = eye F 4)
    (n : I → F) (hn : ∀ i, n i ≠ 0) (t : T) (e : J) (s : F)
    (diag : ∀ p q, p ≠ q → mul (mul L (off X.W t)) R p q = 0)
    (pos : ∀ i, n i * mul (mul L (off X.W t)) R i i =
      s * ((if i = lo e then 1 else 0) - (if i = hi e then 1 else 0))) :
    let f : Mat F 4 4 := fun i p => (n i)⁻¹ * mul L (fun k j => B j k) p i
    ∀ j, act (c2 L) (block X.W 0 · t) e * act (c2 L) (block X.W 1 · t) j =
      -(s * s) * wedge (f (lo e)) (f (hi e)) j := by
  let f : Mat F 4 4 := fun i p => (n i)⁻¹ * mul L (fun k j => B j k) p i
  change ∀ j, act (c2 L) (block X.W 0 · t) e * act (c2 L) (block X.W 1 · t) j =
    -(s * s) * wedge (f (lo e)) (f (hi e)) j
  let A := mul L (off X.W t)
  let D := mul A R
  let Lt : Mat F 4 4 := fun i j => L j i
  let Bt : Mat F 4 4 := fun i j => B j i
  let M := mul A Lt
  let P := act (c2 L) (block X.W 0 · t)
  let Q : J → F := (block X.W 1 · t)
  have leftFactor (i j : J) : c2 A i j = P i * Q j := by
    change c2 (mul L (off X.W t)) i j = _
    rw [← edgeProductCompoundMul L (off X.W t)]
    change finSum 6 (fun k => c2 L i k * c2 (off X.W t) k j) =
      finSum 6 (fun k => c2 L i k * block X.W 0 k t) * Q j
    rw [← finSum_mul_right]
    apply finSum_congr
    intro k
    rw [blocks]
    exact (Semiring.mul_assoc _ _ _).symm
  have transposeCompound (k j : J) : c2 Lt k j = c2 L j k := by
    unfold c2 Lt
    grind
  have factor (j : J) : c2 M e j = P e * act (c2 L) Q j := by
    change c2 (mul A Lt) e j = _
    rw [← edgeProductCompoundMul A Lt]
    change finSum 6 (fun k => c2 A e k * c2 Lt k j) =
      P e * finSum 6 (fun k => c2 L j k * Q k)
    rw [← finSum_mul_left]
    apply finSum_congr
    intro k
    rw [leftFactor, transposeCompound]
    grind
  have removeR : mul D B = A := by
    change mul (mul A R) B = A
    rw [mul_assoc, flipInv inv, mul_eye]
  have unrotate : M = mul D (mul B Lt) := by
    rw [← mul_assoc, removeR]
  have row (i p : I) : M i p = D i i * mul L Bt p i := by
    rw [unrotate]
    change finSum 4 (fun k => D i k * mul B Lt k p) = D i i * mul L Bt p i
    rw [finSum_eq_single i (fun k => D i k * mul B Lt k p)]
    · have h : mul B Lt i p = mul L Bt p i := by
        apply finSum_congr
        intro k
        change B i k * L p k = L p k * B i k
        grind
      rw [h]
    · intro k hk
      rw [show D i k = 0 from diag i k (Ne.symm hk), Semiring.zero_mul]
  have scaleRow (i : I) (a : F) (h : n i * D i i = a) :
      M i = fun p => a * f i p := by
    have d : D i i = (n i)⁻¹ * a := by
      rw [← h, ← Semiring.mul_assoc, Field.inv_mul_cancel (hn i), Semiring.one_mul]
    funext p
    rw [row, d]
    change ((n i)⁻¹ * a) * mul L Bt p i = a * ((n i)⁻¹ * mul L Bt p i)
    grind
  have distinct : ∀ k : J, lo k ≠ hi k := by decide
  have loWeight : n (lo e) * D (lo e) (lo e) = s := by
    have h := pos (lo e)
    simp only [ite_true, ite_eq_right (distinct e)] at h
    change n (lo e) * D (lo e) (lo e) = _ at h
    grind
  have hiWeight : n (hi e) * D (hi e) (hi e) = -s := by
    have h := pos (hi e)
    simp only [ite_true, ite_eq_right (Ne.symm (distinct e))] at h
    change n (hi e) * D (hi e) (hi e) = _ at h
    grind
  have loRow := scaleRow (lo e) s loWeight
  have hiRow := scaleRow (hi e) (-s) hiWeight
  intro j
  change P e * act (c2 L) Q j = -(s * s) * wedge (f (lo e)) (f (hi e)) j
  rw [← factor j]
  change wedge (M (lo e)) (M (hi e)) j = _
  rw [loRow, hiRow]
  unfold wedge
  grind

#print axioms edgeProduct

end GramObstructions.C42
