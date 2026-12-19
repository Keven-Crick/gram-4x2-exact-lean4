-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Compound

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem saturate {F : Type u} [Field F] (P Q M : Mat F 6 9) (C : Mat F 9 6)
    (p : mul P C = eye F 6) (q : mul Q C = eye F 6)
    (nz : ∀ t, (∃ i, P i t ≠ 0) ↔ (∃ j, Q j t ≠ 0))
    (quad : ∀ i j, ∃ v : J → F, ∀ t,
      P i t * Q j t = finSum 6 (fun k => M k t * v k)) :
    ∃ f : J → T, ∃ A B L : Mat F 6 6,
      mul A (fun i j => P i (f j)) = eye F 6 ∧
      mul B (fun i j => Q i (f j)) = eye F 6 ∧
      mul L (fun i j => M i (f j)) = eye F 6 := by
  classical
  obtain ⟨f, A, hA⟩ := extract p
  let Ps : Mat F 6 6 := fun i j => P i (f j)
  let Qs : Mat F 6 6 := fun i j => Q i (f j)
  let Ms : Mat F 6 6 := fun i j => M i (f j)
  let H := mul A P
  have hH (a b : J) : H a (f b) = eye F 6 a b :=
    congrFun (congrFun hA a) b
  have hPs : mul Ps H = P := by
    rw [show H = mul A P from rfl, ← mul_assoc, flipInv hA, eye_mul]

  let V (j : J) : Mat F 6 6 := fun i => Classical.choose (quad i j)
  let R (j : J) : Mat F 6 9 := fun a t => H a t * Q j t
  have hV (j : J) : mul (V j) M = fun i t => P i t * Q j t := by
    funext i t
    calc
      mul (V j) M i t = finSum 6 (fun k => M k t * V j i k) :=
        finSum_congr (fun k => by grind)
      _ = P i t * Q j t := (Classical.choose_spec (quad i j) t).symm
  have hR (j : J) : mul (mul A (V j)) M = R j := by
    rw [mul_assoc, hV j]
    funext a t
    change finSum 6 (fun i => A a i * (P i t * Q j t)) =
      finSum 6 (fun i => A a i * P i t) * Q j t
    rw [← finSum_mul_right]
    exact finSum_congr (fun i => by grind)

  have hQ (a : J) : ∃ j, Q j (f a) ≠ 0 := by
    apply (nz (f a)).mp
    apply Classical.byContradiction; intro hn
    have hz (i : J) : P i (f a) = 0 := by
      apply Classical.byContradiction; intro hi
      exact hn ⟨i, hi⟩
    have hzero : H a (f a) = 0 := calc
      _ = finSum 6 (fun _ => (0 : F)) :=
        finSum_congr (fun i => by rw [hz i, Semiring.mul_zero])
      _ = 0 := finSum_zero 6
    have hone : H a (f a) = 1 := by simpa only [eye, ite_true] using hH a a
    grind
  let j₀ (a : J) : J := Classical.choose (hQ a)
  have hj₀ (a : J) : Q (j₀ a) (f a) ≠ 0 := Classical.choose_spec (hQ a)
  let L : Mat F 6 6 := fun a k => (Q (j₀ a) (f a))⁻¹ * mul A (V (j₀ a)) a k
  have hL : mul L Ms = eye F 6 := by
    funext a b
    calc
      mul L Ms a b = (Q (j₀ a) (f a))⁻¹ * mul (mul A (V (j₀ a))) M a (f b) := by
        change finSum 6 (fun k =>
          ((Q (j₀ a) (f a))⁻¹ * mul A (V (j₀ a)) a k) * M k (f b)) = _
        rw [show mul (mul A (V (j₀ a))) M a (f b) =
          finSum 6 (fun k => mul A (V (j₀ a)) a k * M k (f b)) from rfl,
          ← finSum_mul_left]
        exact finSum_congr (fun k => by grind)
      _ = eye F 6 a b := by
        rw [hR]
        change (Q (j₀ a) (f a))⁻¹ * (H a (f b) * Q (j₀ a) (f b)) = _
        rw [hH]
        by_cases hab : a = b
        · subst b
          simp only [eye, ite_true, Semiring.one_mul, Field.inv_mul_cancel (hj₀ a)]
        · simp only [eye, ite_eq_right hab, Semiring.zero_mul, Semiring.mul_zero]

  let D := mul L M
  have hInterp (j : J) : mul (fun a b => R j a (f b)) D = R j := by
    calc
      _ = mul (mul (mul A (V j)) Ms) (mul L M) := by
        have hsel : (fun a b => R j a (f b)) = mul (mul A (V j)) Ms := by
          funext a b
          exact (congrFun (congrFun (hR j) a) (f b)).symm
        rw [hsel]
      _ = R j := by
        rw [mul_assoc (mul A (V j)) Ms (mul L M), ← mul_assoc Ms L M,
          flipInv hL, eye_mul, hR]
  have hProduct (a j : J) (t : T) : H a t * Q j t = Qs j a * D a t := by
    calc
      _ = finSum 6 (fun b => R j a (f b) * D b t) :=
        (congrFun (congrFun (hInterp j) a) t).symm
      _ = Qs j a * D a t := by
        rw [finSum_eq_single a]
        · change (H a (f a) * Q j (f a)) * D a t = Q j (f a) * D a t
          rw [hH]
          simp only [eye, ite_true, Semiring.one_mul]
        · intro b hb
          change (H a (f b) * Q j (f b)) * D b t = 0
          rw [hH]
          simp only [eye, ite_eq_right (Ne.symm hb), Semiring.zero_mul]

  have hSpan (t : T) : ∃ w : J → F, ∀ j, mul Qs (fun a (_ : Fin 1) => w a) j 0 = Q j t := by
    by_cases hqt : ∃ j, Q j t ≠ 0
    · obtain ⟨i, hi⟩ := (nz t).mpr hqt
      have hht : ∃ a : J, H a t ≠ 0 := by
        apply Classical.byContradiction; intro hn
        have hz (a : J) : H a t = 0 := by
          apply Classical.byContradiction; intro ha
          exact hn ⟨a, ha⟩
        apply hi
        calc
          P i t = mul Ps H i t := (congrFun (congrFun hPs i) t).symm
          _ = finSum 6 (fun _ => (0 : F)) :=
            finSum_congr (fun a => by rw [hz a, Semiring.mul_zero])
          _ = 0 := finSum_zero 6
      obtain ⟨a, ha⟩ := hht
      refine ⟨fun b => if b = a then (H a t)⁻¹ * D a t else 0, ?_⟩
      intro j
      unfold mul
      rw [finSum_eq_single a]
      · simp only [ite_true]
        calc
          Qs j a * ((H a t)⁻¹ * D a t) = (H a t)⁻¹ * (Qs j a * D a t) := by grind
          _ = Q j t := by
            rw [← hProduct a j t, ← Semiring.mul_assoc, Field.inv_mul_cancel ha,
              Semiring.one_mul]
      · intro b hb
        simp only [ite_eq_right hb, Semiring.mul_zero]
    · refine ⟨fun _ => 0, ?_⟩
      intro j
      have hj : Q j t = 0 := by
        apply Classical.byContradiction; intro hn
        exact hqt ⟨j, hn⟩
      rw [hj]
      exact (finSum_congr (g := fun _ => 0) (fun a => Semiring.mul_zero (Qs j a))).trans
        (finSum_zero 6)
  let E : Mat F 6 9 := fun a t => Classical.choose (hSpan t) a
  have hE : mul Qs E = Q := by
    funext j t
    exact Classical.choose_spec (hSpan t) j
  have hRight : mul Qs (mul E C) = eye F 6 := by
    rw [← mul_assoc, hE, q]
  exact ⟨f, A, mul E C, L, hA, flipInv hRight, hL⟩

end GramObstructions.C42
