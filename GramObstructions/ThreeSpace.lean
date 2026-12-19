-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Compound

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

private theorem eq_pivot_or_skip {n : Nat} (p r : Fin (n + 1)) :
    r = p ∨ ∃ j : Fin n, skipIdx p j = r := by
  by_cases hr : r = p
  · exact Or.inl hr
  · right
    have hne : r.val ≠ p.val := fun h => hr (Fin.ext h)
    have hbound := r.isLt
    have hpbound := p.isLt
    by_cases hlt : r.val < p.val
    · let j : Fin n := ⟨r.val, by omega⟩
      have hj : j.val < p.val := hlt
      exact ⟨j, Fin.ext (by simp only [skipIdx, hj, ↓reduceIte, j])⟩
    · let j : Fin n := ⟨r.val - 1, by omega⟩
      have hj : ¬ j.val < p.val := by dsimp only [j]; omega
      refine ⟨j, Fin.ext ?_⟩
      simp only [skipIdx, hj, ↓reduceIte]
      change r.val - 1 + 1 = r.val
      omega

/-- Split off one kernel direction at a time while preserving a right inverse. -/
private theorem kernel_span {m k : Nat} {A : Mat F m (m + k)}
    {B : Mat F (m + k) m} (h : mul A B = eye F m) :
    ∃ U : Mat F (m + k) k, ∀ v : Fin (m + k) → F,
      (∀ j, finSum (m + k) (fun r => A j r * v r) = 0) →
      ∃ z : Fin k → F, ∀ r, v r = finSum k (fun i => U r i * z i) := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i, ?_⟩
    intro v hv
    let V : Mat F m 1 := fun r _ => v r
    have hAV : mul A V = fun _ _ => 0 := by
      funext i j
      exact hv i
    have hV : V = mul B (mul A V) := by
      rw [← mul_assoc, flipInv h]
      exact (eye_mul V).symm
    refine ⟨fun i => Fin.elim0 i, fun r => ?_⟩
    change v r = 0
    calc
      v r = mul B (mul A V) r 0 := congrFun (congrFun hV r) 0
      _ = 0 := by
        rw [hAV]
        unfold mul
        exact (finSum_congr (g := fun _ => 0) (fun _ => by grind)).trans
          (finSum_zero m)
  | succ k ih =>
    let n := m + k
    obtain ⟨x, ⟨p, hp⟩, hx⟩ :=
      homogeneous_system_nontrivial_kernel (show m < n + 1 by dsimp [n]; omega) A
    let A' : Mat F m n := fun i j => A i (skipIdx p j)
    let B' : Mat F n m := fun j l =>
      B (skipIdx p j) l - x (skipIdx p j) * (B p l / x p)
    have hxrest (i : Fin m) :
        finSum n (fun j => A' i j * x (skipIdx p j)) = -(A i p * x p) := by
      have hi := hx i
      rw [finSum_extract p] at hi
      change A i p * x p + finSum n (fun j => A' i j * x (skipIdx p j)) = 0 at hi
      grind
    have h' : mul A' B' = eye F m := by
      funext i l
      have hi := congrFun (congrFun h i) l
      change finSum (n + 1) (fun j => A i j * B j l) = eye F m i l at hi
      rw [finSum_extract p] at hi
      change A i p * B p l +
        finSum n (fun j => A' i j * B (skipIdx p j) l) = eye F m i l at hi
      have hscale : x p * (B p l / x p) = B p l := by grind
      calc
        mul A' B' i l =
            finSum n (fun j => A' i j * B (skipIdx p j) l -
              (A' i j * x (skipIdx p j)) * (B p l / x p)) :=
          finSum_congr (fun j => by unfold B'; grind)
        _ = eye F m i l := by
          rw [finSum_sub, finSum_mul_right, hxrest]
          have heq : -(A i p * x p) * (B p l / x p) = -(A i p * B p l) := by
            calc
              _ = -(A i p * (x p * (B p l / x p))) := by grind
              _ = _ := by rw [hscale]
          rw [heq]
          grind
    obtain ⟨U, hU⟩ := ih h'
    let lift : Mat F (n + 1) k := fun r i =>
      if hs : ∃ j : Fin n, skipIdx p j = r then U (Classical.choose hs) i else 0
    have hliftP (i : Fin k) : lift p i = 0 := by
      have hnone : ¬ ∃ j : Fin n, skipIdx p j = p :=
        fun ⟨j, hj⟩ => skipIdx_ne p j hj
      simp only [lift, hnone, ↓reduceDIte]
    have hliftSkip (j : Fin n) (i : Fin k) : lift (skipIdx p j) i = U j i := by
      have hs : ∃ l : Fin n, skipIdx p l = skipIdx p j := ⟨j, rfl⟩
      have heq : Classical.choose hs = j := skipIdx_injective p (Classical.choose_spec hs)
      simp only [lift, hs, ↓reduceDIte, heq]
    let V : Mat F (n + 1) (k + 1) := fun r i =>
      if hi : i.val < k then lift r ⟨i.val, hi⟩ else x r
    refine ⟨V, ?_⟩
    intro v hv
    let t := v p / x p
    have ht : x p * t = v p := by unfold t; grind
    let y : Fin n → F := fun j => v (skipIdx p j) - x (skipIdx p j) * t
    have hy (i : Fin m) : finSum n (fun j => A' i j * y j) = 0 := by
      have hi := hv i
      change finSum (n + 1) (fun r => A i r * v r) = 0 at hi
      rw [finSum_extract p] at hi
      change A i p * v p + finSum n (fun j => A' i j * v (skipIdx p j)) = 0 at hi
      calc
        _ = finSum n (fun j => A' i j * v (skipIdx p j) -
              (A' i j * x (skipIdx p j)) * t) :=
          finSum_congr (fun j => by unfold y; grind)
        _ = 0 := by
          rw [finSum_sub, finSum_mul_right, hxrest]
          have heq : -(A i p * x p) * t = -(A i p * v p) := by
            calc
              _ = -(A i p * (x p * t)) := by grind
              _ = _ := by rw [ht]
          rw [heq]
          grind
    obtain ⟨z, hz⟩ := hU y hy
    let z' : Fin (k + 1) → F := fun i =>
      if hi : i.val < k then z ⟨i.val, hi⟩ else t
    refine ⟨z', fun r => ?_⟩
    have hsum : finSum (k + 1) (fun i => V r i * z' i) =
        finSum k (fun i => lift r i * z i) + x r * t := by
      change finSum k (fun i : Fin k =>
          V r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * z' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          V r ⟨k, Nat.lt_succ_self k⟩ * z' ⟨k, Nat.lt_succ_self k⟩ = _
      have hinit : finSum k (fun i : Fin k =>
          V r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * z' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          finSum k (fun i => lift r i * z i) :=
        finSum_congr (fun i => by simp only [V, z', i.isLt, ↓reduceDIte])
      rw [hinit]
      simp only [V, z', Nat.lt_irrefl, ↓reduceDIte]
    rw [hsum]
    rcases eq_pivot_or_skip p r with rfl | ⟨j, rfl⟩
    · rw [finSum_congr (g := fun _ => 0) (fun i => by rw [hliftP]; grind),
        finSum_zero, ht]
      grind
    · rw [finSum_congr (g := fun i => U j i * z i) (fun i => by rw [hliftSkip]), ← hz j]
      unfold y
      grind

/-- All columns annihilated by the coefficient matrix have a common three-parameter span. -/
theorem threeSpace (W : WeightedSkewDecomp F 4 2 9) (unit : ∀ i, W.d i = 1) :
    ∃ U : Mat F 9 3, ∀ v : Fin 9 → F,
      (∀ j, finSum 9 (fun r => coeff W r j * v r) = 0) →
      ∃ z : Fin 3 → F, ∀ r, v r = finSum 3 (fun i => U r i * z i) := by
  let A : Mat F 6 9 := fun j r => coeff W r j
  let B : Mat F 9 6 := fun r j => block W 0 j r
  have h : mul A B = eye F 6 := by
    funext i j
    calc
      mul A B i j = mul (block W 0) (coeff W) j i :=
        finSum_congr (fun r => by change coeff W r i * block W 0 j r = _; grind)
      _ = eye F 6 j i := congrFun (congrFun (diagonal W unit 0) j) i
      _ = eye F 6 i j := by
        by_cases hij : i = j
        · subst j
          rfl
        · simp only [eye, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  exact kernel_span (m := 6) (k := 3) h

end GramObstructions.C42
