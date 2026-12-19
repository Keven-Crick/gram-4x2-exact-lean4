-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.LinearAlgebra

namespace GramObstructions.C42

open Std Lean.Grind

universe u

abbrev Mat (F : Type u) (m n : Nat) := Fin m → Fin n → F

variable {F : Type u} {m n p q : Nat}

def mul [Zero F] [Add F] [Mul F] (A : Mat F m n) (B : Mat F n p) :
    Mat F m p := fun i k => finSum n (fun j => A i j * B j k)

def eye (F : Type u) [Field F] (n : Nat) : Mat F n n :=
  fun i j => if i = j then 1 else 0

variable [Field F]

theorem mul_assoc (A : Mat F m n) (B : Mat F n p) (D : Mat F p q) :
    mul (mul A B) D = mul A (mul B D) := by
  funext i k
  calc
    mul (mul A B) D i k =
        finSum p (fun l => finSum n (fun j => (A i j * B j l) * D l k)) := by
      exact finSum_congr (fun l => (finSum_mul_right n _ (D l k)).symm)
    _ = finSum n (fun j => finSum p (fun l => (A i j * B j l) * D l k)) :=
      finSum_comm p n _
    _ = mul A (mul B D) i k := by
      apply finSum_congr
      intro j
      change finSum p (fun l => (A i j * B j l) * D l k) =
        A i j * finSum p (fun l => B j l * D l k)
      rw [← finSum_mul_left]
      exact finSum_congr (fun l => by grind)

theorem eye_mul (A : Mat F m n) : mul (eye F m) A = A := by
  funext i k
  change finSum m (fun j => eye F m i j * A j k) = A i k
  rw [finSum_eq_single i (fun j => eye F m i j * A j k)]
  · rw [eye, ite_eq_left (show i = i from rfl), Semiring.one_mul]
  · intro j hj
    rw [eye, ite_eq_right (Ne.symm hj)]
    grind

theorem mul_eye (A : Mat F m n) : mul A (eye F n) = A := by
  funext i k
  change finSum n (fun j => A i j * eye F n j k) = A i k
  rw [finSum_eq_single k (fun j => A i j * eye F n j k)]
  · rw [eye, ite_eq_left (show k = k from rfl), Semiring.mul_one]
  · intro j hj
    rw [eye, ite_eq_right hj]
    grind

private theorem mul_sub (A : Mat F m n) (B D : Mat F n p) :
    mul A (fun i j => B i j - D i j) =
      fun i j => mul A B i j - mul A D i j := by
  funext i k
  unfold mul
  rw [← finSum_sub]
  exact finSum_congr (fun j => by grind)

private theorem transpose_mul (A : Mat F m n) (B : Mat F n p) :
    (fun i j => mul A B j i) = mul (fun i j => B j i) (fun i j => A j i) := by
  funext i k
  exact finSum_congr (fun j => by grind)

private theorem width_bound {A : Mat F m n} {B : Mat F n m}
    (h : mul A B = eye F m) : m ≤ n := by
  by_cases hlt : n < m
  · let T : Mat F n m := fun i j => A j i
    let S : Mat F m n := fun i j => B j i
    have hST : mul S T = eye F m := by
      rw [← transpose_mul A B, h]
      funext i j
      by_cases hij : i = j
      · subst j
        rfl
      · simp only [eye, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    obtain ⟨x, ⟨k, hk⟩, hx⟩ := homogeneous_system_nontrivial_kernel hlt T
    let X : Mat F m 1 := fun i _ => x i
    have hTX : mul T X = fun _ _ => 0 := by
      funext i j
      exact hx i
    have hX : X = mul S (mul T X) := by
      rw [← mul_assoc, hST, eye_mul]
    have hz : x k = 0 := calc
      x k = mul S (mul T X) k 0 := congrFun (congrFun hX k) 0
      _ = 0 := by
        rw [hTX]
        unfold mul
        exact (finSum_congr (g := fun _ => 0) (fun _ => by grind)).trans
          (finSum_zero n)
    exact False.elim (hk hz)
  · omega

/-- A square matrix with a right inverse has the same matrix as its left inverse. -/
theorem flipInv {A B : Mat F n n} (h : mul A B = eye F n) :
    mul B A = eye F n := by
  funext i k
  let Y : Mat F n 1 := fun j _ => mul B A j k - eye F n j k
  have hAY : mul A Y = fun _ _ => 0 := by
    let U : Mat F n 1 := fun j _ => A j k
    let V : Mat F n 1 := fun j _ => eye F n j k
    change mul A (fun j l => mul B U j l - V j l) = _
    rw [mul_sub, ← mul_assoc, h, eye_mul]
    funext j l
    have hv : mul A V j l = A j k := congrFun (congrFun (mul_eye A) j) k
    change A j k - mul A V j l = 0
    rw [hv]
    grind
  let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let D : Mat F n (n + 1) := fun j l =>
    if hl : l.val < n then B j ⟨l.val, hl⟩ else Y j 0
  obtain ⟨x, ⟨s, hs⟩, hx⟩ :=
    homogeneous_system_nontrivial_kernel (Nat.lt_succ_self n) D
  let X : Mat F n 1 := fun j _ => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  let t : F := x last
  have hrel (j : Fin n) : mul B X j 0 + Y j 0 * t = 0 := by
    have hj := hx j
    change (finSum n (fun l : Fin n =>
        D j ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩ * X l 0)) + D j last * t = 0 at hj
    have hinit : finSum n (fun l : Fin n =>
        D j ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩ * X l 0) = mul B X j 0 := by
      apply finSum_congr
      intro l
      simp only [D, l.isLt, ↓reduceDIte]
    have hend : D j last = Y j 0 := by
      simp only [D, last, Nat.lt_irrefl, ↓reduceDIte]
    rwa [hinit, hend] at hj
  have hBX : mul B X = fun j _ => -(Y j 0 * t) := by
    funext j l
    have hl : l = 0 := Fin.ext (by have := l.isLt; omega)
    subst l
    have hj := hrel j
    grind
  have hzero (j : Fin n) : X j 0 = 0 := calc
    X j 0 = mul A (mul B X) j 0 := by rw [← mul_assoc, h, eye_mul]
    _ = -(mul A Y j 0 * t) := by
      rw [hBX]
      unfold mul
      rw [← finSum_mul_right, ← finSum_neg]
      exact finSum_congr (fun l => by grind)
    _ = 0 := by rw [hAY]; grind
  have hslast : s = last := by
    apply Fin.ext
    by_cases hsn : s.val < n
    · exact False.elim (hs (hzero ⟨s.val, hsn⟩))
    · change s.val = n
      have := s.isLt
      omega
  have ht : t ≠ 0 := by
    rw [hslast] at hs
    exact hs
  have hBi : mul B X i 0 = 0 := by
    unfold mul
    exact (finSum_congr (g := fun _ => 0) (fun j => by rw [hzero]; grind)).trans
      (finSum_zero n)
  have hi := hrel i
  rw [hBi] at hi
  have hy : Y i 0 = 0 := by grind
  change mul B A i k - eye F n i k = 0 at hy
  grind

/-- Select columns of a matrix with a right inverse to obtain a square matrix with a left inverse. -/
theorem extract {A : Mat F m n} {B : Mat F n m} (h : mul A B = eye F m) :
    ∃ f : Fin m → Fin n, ∃ C : Mat F m m,
      mul C (fun i j => A i (f j)) = eye F m := by
  induction n with
  | zero =>
    have hmn := width_bound h
    have hm : m = 0 := by omega
    subst m
    exact ⟨fun i => i, B, flipInv h⟩
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst m
      exact ⟨fun i => i, B, flipInv h⟩
    · have hmn := width_bound h
      have hlt : m < n + 1 := by omega
      obtain ⟨x, ⟨pivot, hpivot⟩, hx⟩ :=
        homogeneous_system_nontrivial_kernel hlt A
      let A' : Mat F m n := fun i j => A i (skipIdx pivot j)
      let B' : Mat F n m := fun j k =>
        B (skipIdx pivot j) k - (x (skipIdx pivot j) / x pivot) * B pivot k
      have h' : mul A' B' = eye F m := by
        funext i k
        have hAi : A i pivot * x pivot +
            finSum n (fun j => A' i j * x (skipIdx pivot j)) = 0 := by
          have hi := hx i
          rwa [finSum_extract pivot] at hi
        have hAB : A i pivot * B pivot k +
            finSum n (fun j => A' i j * B (skipIdx pivot j) k) = eye F m i k := by
          have hi := congrFun (congrFun h i) k
          change finSum (n + 1) (fun j => A i j * B j k) = eye F m i k at hi
          rwa [finSum_extract pivot] at hi
        have hc : x pivot * (B pivot k / x pivot) = B pivot k := by grind
        calc
          mul A' B' i k =
              finSum n (fun j => A' i j * B (skipIdx pivot j) k -
                (A' i j * x (skipIdx pivot j)) * (B pivot k / x pivot)) :=
            finSum_congr (fun j => by unfold B'; grind)
          _ = finSum n (fun j => A' i j * B (skipIdx pivot j) k) -
                finSum n (fun j => A' i j * x (skipIdx pivot j)) *
                  (B pivot k / x pivot) := by
            rw [finSum_sub, finSum_mul_right]
          _ = eye F m i k := by
            have hz : finSum n (fun j => A' i j * x (skipIdx pivot j)) =
                -(A i pivot * x pivot) := by grind
            rw [hz]
            have hscale : (-(A i pivot * x pivot)) * (B pivot k / x pivot) =
                -(A i pivot * B pivot k) := by
              calc
                _ = -(A i pivot * (x pivot * (B pivot k / x pivot))) := by grind
                _ = _ := by rw [hc]
            rw [hscale]
            grind
      obtain ⟨f, C, hC⟩ := ih h'
      exact ⟨fun j => skipIdx pivot (f j), C, hC⟩

end GramObstructions.C42
