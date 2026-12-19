-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Frame42
import GramObstructions.Interpolation

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem directions {F : Type u} [Field F] (X : SatFrame F) (t : T) :
    ∃ (j : J) (b : F), (∀ k, X.U t k = b * X.U (X.f j) k) ∧
      ∃ a : F, ∀ i, block X.W 0 i t = a * block X.W 0 i (X.f j) := by
  let P : Mat F 6 9 := block X.W 0
  let Q : Mat F 6 9 := block X.W 1
  let M : Mat F 6 9 := fun i r => mon (X.U r) i
  have offSpan (p q : I) : ∃ z : Fin 3 → F, ∀ r,
      off X.W r p q = finSum 3 (fun k => X.U r k * z k) :=
    X.parametrizes (fun r => off X.W r p q) (offZero X.W p q)
  have quad (i j : J) : ∃ v : J → F, ∀ r,
      P i r * Q j r = finSum 6 (fun k => M k r * v k) := by
    obtain ⟨v, hv⟩ := liftMinor X.U (off X.W) offSpan i j
    exact ⟨v, fun r => (blocks X.W r i j).symm.trans (hv r)⟩
  have zeroFactor (x y : F) (hy : y ≠ 0) (h : x * y = 0) : x = 0 := by
    have hc := congrArg (fun z : F => z * y⁻¹) h
    change (x * y) * y⁻¹ = 0 * y⁻¹ at hc
    simpa only [Semiring.mul_assoc, Field.mul_inv_cancel hy,
      Semiring.mul_one, Semiring.zero_mul] using hc
  by_cases hn : ∃ i, M i t ≠ 0
  · obtain ⟨j, c, hc, hm⟩ :=
      interpolation_column P Q M X.f X.A X.B X.L X.leftP X.leftQ X.leftM quad t hn
    obtain ⟨b, hb⟩ := monProportional (X.U t) (X.U (X.f j)) c hm
    have hLM : mul X.L M j t = c := by
      have hs : mul X.L M j (X.f j) = 1 := by
        have h : mul X.L M j (X.f j) = eye F 6 j j := congrFun (congrFun X.leftM j) j
        simpa only [eye, ite_true] using h
      calc
        mul X.L M j t = finSum 6 (fun k => c * (X.L j k * M k (X.f j))) := by
          change finSum 6 (fun k => X.L j k * M k t) = _
          exact finSum_congr (fun k => by rw [hm k]; grind)
        _ = c * mul X.L M j (X.f j) := finSum_mul_left 6 c _
        _ = c := by rw [hs, Semiring.mul_one]
    have hd : mul X.A P j t * mul X.B Q j t = c := by
      rw [← hLM]
      simpa only [ite_true] using
        interpolation P Q M X.f X.A X.B X.L X.leftP X.leftQ X.leftM quad t j j
    have hq : mul X.B Q j t ≠ 0 := by
      intro h
      apply hc
      rw [h, Semiring.mul_zero] at hd
      exact hd.symm
    have hp (k : J) (hk : k ≠ j) : mul X.A P k t = 0 := by
      apply zeroFactor _ _ hq
      simpa only [ite_eq_right hk] using
        interpolation P Q M X.f X.A X.B X.L X.leftP X.leftQ X.leftM quad t k j
    let S : Mat F 6 6 := fun i k => P i (X.f k)
    have hS : mul S X.A = eye F 6 := flipInv X.leftP
    have hrestore : mul S (mul X.A P) = P := by
      rw [← mul_assoc, hS, eye_mul]
    refine ⟨j, b, hb, mul X.A P j t, fun i => ?_⟩
    change P i t = mul X.A P j t * P i (X.f j)
    calc
      P i t = finSum 6 (fun k => S i k * mul X.A P k t) :=
        (congrFun (congrFun hrestore i) t).symm
      _ = S i j * mul X.A P j t := by
        apply finSum_eq_single
        intro k hk
        rw [hp k hk, Semiring.mul_zero]
      _ = mul X.A P j t * P i (X.f j) := by
        change P i (X.f j) * mul X.A P j t = mul X.A P j t * P i (X.f j)
        grind
  · have hm (i : J) : M i t = 0 :=
      Classical.byContradiction (fun h => hn ⟨i, h⟩)
    have hu (k : Fin 3) : X.U t k = 0 := by
      have indices : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      have hs : X.U t k * X.U t k = 0 := by
        rcases indices k with rfl | rfl | rfl
        · exact hm 0
        · exact hm 3
        · exact hm 5
      exact Classical.byContradiction (fun hk => hk (zeroFactor _ _ hk hs))
    have hprod (i j : J) : P i t * Q j t = 0 := by
      obtain ⟨v, hv⟩ := quad i j
      rw [hv t]
      exact (finSum_congr (g := fun _ => 0) (fun k => by
        rw [hm k, Semiring.zero_mul])).trans (finSum_zero 6)
    have hpq (i : J) : P i t = Q i t := by
      have hker (j : J) :
          finSum 9 (fun r => coeff X.W r j * (P i r - Q i r)) = 0 := by
        have hp : finSum 9 (fun r => P i r * coeff X.W r j) = eye F 6 i j :=
          congrFun (congrFun (diagonal X.W X.unit 0) i) j
        have hq : finSum 9 (fun r => Q i r * coeff X.W r j) = eye F 6 i j :=
          congrFun (congrFun (diagonal X.W X.unit 1) i) j
        rw [finSum_congr (g := fun r => P i r * coeff X.W r j -
          Q i r * coeff X.W r j) (fun r => by grind), finSum_sub, hp, hq]
        grind
      obtain ⟨z, hz⟩ := X.parametrizes (fun r => P i r - Q i r) hker
      have hdiff : P i t - Q i t = 0 := (hz t).trans
        ((finSum_congr (g := fun _ => 0) (fun k => by
          rw [hu k, Semiring.zero_mul])).trans (finSum_zero 3))
      grind
    refine ⟨0, 0, fun k => ?_, 0, fun i => ?_⟩
    · rw [hu k, Semiring.zero_mul]
    · change P i t = 0 * P i (X.f 0)
      rw [Semiring.zero_mul]
      have hs := hprod i i
      rw [← hpq i] at hs
      exact Classical.byContradiction (fun hi => hi (zeroFactor _ _ hi hs))

#print axioms directions

end GramObstructions.C42
