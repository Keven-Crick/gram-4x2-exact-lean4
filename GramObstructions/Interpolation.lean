-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Compound

namespace GramObstructions.C42

open Std Lean.Grind

universe u

variable {F : Type u} [Field F]

private theorem sum_rows (M : Mat F 6 9) (a : J → F) (v : J → J → F) (t : T) :
    finSum 6 (fun s => a s * finSum 6 (fun k => M k t * v s k)) =
      finSum 6 (fun k => M k t * finSum 6 (fun s => a s * v s k)) := by
  calc
    _ = finSum 6 (fun s => finSum 6 (fun k => M k t * (a s * v s k))) := by
      apply finSum_congr
      intro s
      rw [← finSum_mul_left]
      exact finSum_congr (fun k => by grind)
    _ = finSum 6 (fun k => finSum 6 (fun s => M k t * (a s * v s k))) :=
      finSum_comm 6 6 _
    _ = _ := finSum_congr (fun k => finSum_mul_left 6 (M k t) _)

theorem interpolation (P Q M : Mat F 6 9) (f : J → T) (A B L : Mat F 6 6)
    (p : mul A (fun i j => P i (f j)) = eye F 6)
    (q : mul B (fun i j => Q i (f j)) = eye F 6)
    (l : mul L (fun i j => M i (f j)) = eye F 6)
    (quad : ∀ i j, ∃ v : J → F, ∀ t,
      P i t * Q j t = finSum 6 (fun k => M k t * v k))
    (r : T) (i j : J) :
    mul A P i r * mul B Q j r = if i = j then mul L M i r else 0 := by
  classical
  let v (s h : J) : J → F := Classical.choose (quad s h)
  have hv (s h : J) (t : T) :
      P s t * Q h t = finSum 6 (fun k => M k t * v s h k) :=
    Classical.choose_spec (quad s h) t
  let V : Mat F 1 6 := fun _ k => finSum 6 (fun s =>
    A i s * finSum 6 (fun h => B j h * v s h k))
  have hspan (t : T) : mul A P i t * mul B Q j t = mul V M 0 t := by
    calc
      _ = finSum 6 (fun s => A i s * finSum 6 (fun h =>
          B j h * (P s t * Q h t))) := by
        change finSum 6 (fun s => A i s * P s t) *
          finSum 6 (fun h => B j h * Q h t) = _
        rw [← finSum_mul_right]
        apply finSum_congr
        intro s
        rw [← finSum_mul_left, ← finSum_mul_left]
        exact finSum_congr (fun h => by grind)
      _ = finSum 6 (fun s => A i s * finSum 6 (fun k =>
          M k t * finSum 6 (fun h => B j h * v s h k))) := by
        apply finSum_congr
        intro s
        apply congrArg (fun z => A i s * z)
        simp only [hv]
        exact sum_rows M (B j) (v s) t
      _ = finSum 6 (fun k => M k t * V 0 k) :=
        sum_rows M (A i) (fun s k => finSum 6 (fun h => B j h * v s h k)) t
      _ = mul V M 0 t := finSum_congr (fun k => by grind)
  let S : Mat F 6 6 := fun k h => M k (f h)
  let D : Mat F 1 6 := fun _ h => if i = j then eye F 6 i h else 0
  have hsample : mul V S = D := by
    funext a h
    have ha : a = 0 := Fin.ext (by have := a.isLt; omega)
    subst a
    change mul V M 0 (f h) = _
    have hp : mul A P i (f h) = eye F 6 i h := congrFun (congrFun p i) h
    have hq : mul B Q j (f h) = eye F 6 j h := congrFun (congrFun q j) h
    rw [← hspan, hp, hq]
    by_cases hih : i = h
    · subst h
      by_cases hij : i = j
      · subst j
        simp [D, eye, Semiring.one_mul]
      · simp [D, eye, hij, Ne.symm hij, Semiring.one_mul]
    · by_cases hij : i = j
      · subst j; simp [D, eye, hih, Semiring.zero_mul]
      · simp [D, eye, hih, hij, Semiring.zero_mul]
  have hS : mul S L = eye F 6 := flipInv l
  have hV : V = mul D L := by
    rw [← hsample, mul_assoc, hS, mul_eye]
  rw [hspan, hV, mul_assoc]
  change finSum 6 (fun h => D 0 h * mul L M h r) = _
  by_cases hij : i = j
  · rw [ite_eq_left hij, finSum_eq_single i (fun h => D 0 h * mul L M h r)]
    · simp [D, eye, hij, Semiring.one_mul]
    · intro h hh
      subst j; simp [D, eye, Ne.symm hh, Semiring.zero_mul]
  · rw [ite_eq_right hij]
    exact (finSum_congr (g := fun _ => 0)
      (fun h => by simp [D, hij, Semiring.zero_mul])).trans (finSum_zero 6)

/-- A nonzero column is proportional to a sampled column. -/
theorem interpolation_column (P Q M : Mat F 6 9) (f : J → T) (A B L : Mat F 6 6)
    (p : mul A (fun i j => P i (f j)) = eye F 6)
    (q : mul B (fun i j => Q i (f j)) = eye F 6)
    (l : mul L (fun i j => M i (f j)) = eye F 6)
    (quad : ∀ i j, ∃ v : J → F, ∀ t,
      P i t * Q j t = finSum 6 (fun k => M k t * v k))
    (r : T) (hne : ∃ i, M i r ≠ 0) :
    ∃ (j : J) (c : F), c ≠ 0 ∧ ∀ i, M i r = c * M i (f j) := by
  let S : Mat F 6 6 := fun k h => M k (f h)
  have hS : mul S L = eye F 6 := flipInv l
  have hrestore : mul S (mul L M) = M := by
    rw [← mul_assoc, hS, eye_mul]
  have hrow (i : J) : M i r = finSum 6 (fun k => M i (f k) * mul L M k r) :=
    (congrFun (congrFun hrestore i) r).symm
  have hn : ∃ j, mul L M j r ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    obtain ⟨i, hi⟩ := hne
    apply hi
    rw [hrow i]
    exact (finSum_congr (g := fun _ => 0) (fun k => by
      have hk : mul L M k r = 0 := Classical.byContradiction (fun h => hall ⟨k, h⟩)
      simp [hk, Semiring.mul_zero])).trans (finSum_zero 6)
  obtain ⟨j, hj⟩ := hn
  have hdiag : mul A P j r * mul B Q j r = mul L M j r := by
    simpa only [ite_true] using interpolation P Q M f A B L p q l quad r j j
  have hy : mul B Q j r ≠ 0 := by
    intro hy
    apply hj
    rw [← hdiag, hy, Semiring.mul_zero]
  have hz (k : J) (hk : k ≠ j) : mul L M k r = 0 := by
    have hoff : mul A P k r * mul B Q j r = 0 := by
      simpa only [ite_eq_right hk] using interpolation P Q M f A B L p q l quad r k j
    have hx : mul A P k r = 0 := by
      have hc := congrArg (fun z => z * (mul B Q j r)⁻¹) hoff
      change (mul A P k r * mul B Q j r) * (mul B Q j r)⁻¹ =
        0 * (mul B Q j r)⁻¹ at hc
      have hinv : mul B Q j r * (mul B Q j r)⁻¹ = 1 := by
        calc
          _ = (mul B Q j r)⁻¹ * mul B Q j r := by grind
          _ = 1 := Field.inv_mul_cancel hy
      rwa [Semiring.mul_assoc, hinv, Semiring.mul_one, Semiring.zero_mul] at hc
    have hd : mul A P k r * mul B Q k r = mul L M k r := by
      simpa only [ite_true] using interpolation P Q M f A B L p q l quad r k k
    rw [← hd, hx, Semiring.zero_mul]
  refine ⟨j, mul L M j r, hj, fun i => ?_⟩
  rw [hrow i, finSum_eq_single j (fun k => M i (f k) * mul L M k r)]
  · grind
  · intro k hk
    rw [hz k hk, Semiring.mul_zero]

end GramObstructions.C42
