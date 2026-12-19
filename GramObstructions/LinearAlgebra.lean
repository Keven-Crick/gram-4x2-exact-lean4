-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Finite-Dimensional Linear Algebra and Quadratic Inertia over Ordered Fields

Pure-`Init` foundations for finite sums, homogeneous Gaussian elimination over arbitrary fields,
orthogonality, and negative-definite quadratic-form obstructions over arbitrary ordered fields.
-/

namespace GramObstructions

open Std Lean.Grind

/-- Finite sum `∑_{i : Fin n} f i` over an additive monoid with zero. -/
def finSum {α : Type u} [Zero α] [Add α] : (n : Nat) → (Fin n → α) → α
  | 0, _ => 0
  | n + 1, f =>
      finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

section CommRingSums

variable {R : Type u} [CommRing R]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    grind

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h _), h]

theorem finSum_add (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero =>
    simp only [finSum]
    grind
  | succ n ih =>
    simp only [finSum, ih]
    grind

theorem finSum_sub (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero =>
    simp only [finSum]
    grind
  | succ n ih =>
    simp only [finSum, ih]
    grind

theorem finSum_neg (n : Nat) (f : Fin n → R) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero =>
    simp only [finSum]
    grind
  | succ n ih =>
    simp only [finSum, ih]
    grind

theorem finSum_mul_left (n : Nat) (c : R) (f : Fin n → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero =>
    simp only [finSum]
    grind
  | succ n ih =>
    simp only [finSum, ih]
    grind

theorem finSum_mul_right (n : Nat) (f : Fin n → R) (c : R) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero =>
    simp only [finSum]
    grind
  | succ n ih =>
    simp only [finSum, ih]
    grind

theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum, ih]
    exact (finSum_add n _ _).symm

theorem finSum_eq_single {n : Nat} (i₀ : Fin n) (f : Fin n → R)
    (hz : ∀ i : Fin n, i ≠ i₀ → f i = 0) : finSum n f = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSum]
    by_cases hlast : i₀.val = n
    · have hi₀ : i₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst hi₀
      have hzero : finSum n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero n
        · intro i
          apply hz
          intro heq
          have : i.val = n := congrArg Fin.val heq
          omega
      rw [hzero]
      grind
    · have hlt : i₀.val < n := by omega
      let i' : Fin n := ⟨i₀.val, hlt⟩
      have hsub : finSum n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = f i₀ := by
        have := ih i' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (by
          intro i hne
          apply hz
          intro heq
          apply hne
          apply Fin.ext
          have hv : i.val = i₀.val := congrArg Fin.val heq
          exact hv)
        exact this
      have hend : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        apply hz
        intro heq
        apply hlast
        exact (congrArg Fin.val heq).symm
      rw [hsub, hend]
      grind

/-- Embed `Fin n` into `Fin (n + 1)` skipping index `p`. -/
def skipIdx {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < p.val then
    ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem skipIdx_ne {n : Nat} (p : Fin (n + 1)) (j : Fin n) : skipIdx p j ≠ p := by
  unfold skipIdx
  by_cases hj : j.val < p.val <;> simp only [hj, ↓reduceIte] <;>
    (intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)

theorem skipIdx_injective {n : Nat} (p : Fin (n + 1)) {j₁ j₂ : Fin n}
    (h : skipIdx p j₁ = skipIdx p j₂) : j₁ = j₂ := by
  unfold skipIdx at h
  apply Fin.ext
  by_cases h1 : j₁.val < p.val <;> by_cases h2 : j₂.val < p.val <;>
    simp only [h1, h2, ↓reduceIte] at h <;>
    (have hv := congrArg Fin.val h; dsimp only at hv; omega)

theorem finSum_extract {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → R) :
    finSum (n + 1) f = f p + finSum n (fun j => f (skipIdx p j)) := by
  induction n with
  | zero =>
    have hp : p = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    subst hp
    simp only [finSum]
    grind
  | succ n ih =>
    by_cases hp : p.val = n + 1
    · have hpeq : p = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hp
      subst hpeq
      have lhs_step : finSum (n + 2) f =
          finSum (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
      rw [lhs_step]
      have hskip : ∀ j : Fin (n + 1),
          skipIdx ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ j =
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
        intro j
        unfold skipIdx
        have hj : j.val < n + 1 := j.isLt
        simp only [hj, ↓reduceIte]
      rw [finSum_congr (fun j => congrArg f (hskip j))]
      grind
    · have hlt : p.val < n + 1 := by omega
      let p' : Fin (n + 1) := ⟨p.val, hlt⟩
      have step1 : finSum (n + 2) f =
          finSum (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
      rw [step1, ih p' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      have step2 : finSum (n + 1) (fun j => f (skipIdx p j)) =
          finSum n (fun j : Fin n =>
            f (skipIdx p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) +
          f (skipIdx p ⟨n, Nat.lt_succ_self n⟩) := rfl
      rw [step2]
      have hmatch : ∀ j : Fin n,
          skipIdx p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ =
          ⟨(skipIdx p' j).val, Nat.lt_succ_of_lt (skipIdx p' j).isLt⟩ := by
        intro j
        apply Fin.ext
        unfold skipIdx
        by_cases hj : j.val < p.val <;> simp only [p', hj, ↓reduceIte]
      have hlast : skipIdx p ⟨n, Nat.lt_succ_self n⟩ =
          ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        apply Fin.ext
        unfold skipIdx
        have hnot : ¬(n < p.val) := by omega
        simp only [hnot, ↓reduceIte]
      have hfp : f ⟨p'.val, Nat.lt_succ_of_lt p'.isLt⟩ = f p := by
        congr 1
      rw [finSum_congr (fun j => congrArg f (hmatch j)), hlast, hfp]
      grind

theorem finSum_split (a b : Nat) (f : Fin (a + b) → R) :
    finSum (a + b) f =
      finSum a (fun i => f ⟨i.val, by omega⟩) +
      finSum b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    have hEq : a + 0 = a := Nat.add_zero a
    simp only [Nat.add_zero, finSum]
    have hcongr : finSum a f = finSum a (fun i : Fin a => f ⟨i.val, i.isLt⟩) :=
      finSum_congr (fun _ => rfl)
    rw [hcongr]
    grind
  | succ b ih =>
    have hsucc : a + (b + 1) = (a + b) + 1 := by omega
    let f' : Fin ((a + b) + 1) → R := fun k => f ⟨k.val, by omega⟩
    have h0 : finSum (a + (b + 1)) f = finSum ((a + b) + 1) f' := by
      cases hsucc
      exact finSum_congr (fun _ => rfl)
    rw [h0]
    simp only [finSum]
    rw [ih (fun k => f ⟨k.val, by omega⟩)]
    grind

end CommRingSums

section FieldKernel

open Classical

/-- Homogeneous Gaussian elimination over any field `F`: every system of `m` homogeneous linear
equations in `n > m` unknowns has a nonzero solution. -/
theorem homogeneous_system_nontrivial_kernel
    {F : Type u} [Field F] {m n : Nat} (hmn : m < n) (A : Fin m → Fin n → F) :
    ∃ x : Fin n → F, (∃ j : Fin n, x j ≠ 0) ∧
      ∀ i : Fin m, finSum n (fun j => A i j * x j) = 0 := by
  induction m generalizing n with
  | zero =>
    refine ⟨fun j => if j.val = 0 then 1 else 0, ?_, ?_⟩
    · refine ⟨⟨0, hmn⟩, ?_⟩
      simp only [↓reduceIte]
      exact Field.zero_ne_one.symm
    · intro i
      exact Fin.elim0 i
  | succ m ih =>
    match n with
    | 0 => omega
    | n' + 1 =>
      have hmn' : m < n' := by omega
      let r : Fin (n' + 1) → F := A ⟨m, Nat.lt_succ_self m⟩
      by_cases hall : ∀ j : Fin (n' + 1), r j = 0
      · let A₀ : Fin m → Fin n' → F :=
          fun i j => A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        obtain ⟨y, ⟨j₀, hj₀⟩, hy⟩ := ih hmn' A₀
        let x : Fin (n' + 1) → F :=
          fun j => if h : j.val < n' then y ⟨j.val, h⟩ else 0
        refine ⟨x, ⟨⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩, ?_⟩, ?_⟩
        · simp only [x, j₀.isLt, ↓reduceDIte]
          exact hj₀
        · intro i
          by_cases him : i.val = m
          · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
            subst hi
            rw [finSum_congr (g := fun _ => 0)]
            · exact finSum_zero (n' + 1)
            · intro j
              have hr0 : A ⟨m, Nat.lt_succ_self m⟩ j = 0 := hall j
              rw [hr0]
              grind
          · have hilt : i.val < m := by omega
            simp only [finSum]
            have hlast : x ⟨n', Nat.lt_succ_self n'⟩ = 0 := by
              simp only [x, Nat.lt_irrefl, ↓reduceDIte]
            have hinit : finSum n' (fun j : Fin n' =>
                A i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
                  x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                finSum n' (fun j : Fin n' => A₀ ⟨i.val, hilt⟩ j * y j) := by
              apply finSum_congr
              intro j
              have hj : j.val < n' := j.isLt
              simp only [x, hj, ↓reduceDIte, A₀]
            rw [hinit, hy ⟨i.val, hilt⟩, hlast]
            grind
      · have hex : ∃ p : Fin (n' + 1), r p ≠ 0 := by
          apply Classical.byContradiction
          intro hne
          apply hall
          intro j
          apply Classical.byContradiction
          intro hj
          exact hne ⟨j, hj⟩
        obtain ⟨p, hp⟩ := hex
        let A' : Fin m → Fin n' → F := fun i j =>
          A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (skipIdx p j) -
          A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ p * (r (skipIdx p j) / r p)
        obtain ⟨y, ⟨j₀, hj₀⟩, hy⟩ := ih hmn' A'
        let xp : F := -(finSum n' (fun j => r (skipIdx p j) * y j)) / r p
        let x : Fin (n' + 1) → F := fun k =>
          if hkp : k = p then xp
          else if hlt : k.val < p.val then y ⟨k.val, by omega⟩
          else y ⟨k.val - 1, by
            have hk : k.val < n' + 1 := k.isLt
            have hne : k.val ≠ p.val := fun he => hkp (Fin.ext he)
            omega⟩
        have hx_p : x p = xp := by simp only [x, ↓reduceDIte]
        have hx_skip : ∀ j : Fin n', x (skipIdx p j) = y j := by
          intro j
          have hne : skipIdx p j ≠ p := skipIdx_ne p j
          simp only [x, hne, ↓reduceDIte]
          unfold skipIdx
          by_cases hj : j.val < p.val
          · simp only [hj, ↓reduceIte, ↓reduceDIte]
          · have hnot : ¬((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n' + 1)).val < p.val) := by
              dsimp only
              omega
            simp only [hj, ↓reduceIte, hnot, ↓reduceDIte]
            exact congrArg y (Fin.ext (by dsimp only; omega))
        refine ⟨x, ⟨skipIdx p j₀, ?_⟩, ?_⟩
        · rw [hx_skip]
          exact hj₀
        · intro i
          rw [finSum_extract p (fun k => A i k * x k), hx_p]
          have hrest : finSum n' (fun j => A i (skipIdx p j) * x (skipIdx p j)) =
              finSum n' (fun j => A i (skipIdx p j) * y j) :=
            finSum_congr (fun j => by rw [hx_skip])
          rw [hrest]
          by_cases him : i.val = m
          · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
            subst hi
            change r p * xp + finSum n' (fun j => r (skipIdx p j) * y j) = 0
            simp only [xp]
            grind
          · have hilt : i.val < m := by omega
            have hyi := hy ⟨i.val, hilt⟩
            simp only [A'] at hyi
            have hsplit_eq : finSum n' (fun j =>
                (A i (skipIdx p j) - A i p * (r (skipIdx p j) / r p)) * y j) =
                finSum n' (fun j => A i (skipIdx p j) * y j) -
                A i p * ((1 / r p) * finSum n' (fun j => r (skipIdx p j) * y j)) := by
              rw [finSum_congr (g := fun j =>
                A i (skipIdx p j) * y j -
                A i p * ((1 / r p) * (r (skipIdx p j) * y j)))]
              · rw [finSum_sub, ← finSum_mul_left, ← finSum_mul_left]
              · intro j
                grind
            have hi_eq : finSum n' (fun j =>
                (A ⟨i.val, Nat.lt_succ_of_lt hilt⟩ (skipIdx p j) -
                 A ⟨i.val, Nat.lt_succ_of_lt hilt⟩ p * (r (skipIdx p j) / r p)) * y j) =
                finSum n' (fun j =>
                (A i (skipIdx p j) - A i p * (r (skipIdx p j) / r p)) * y j) := rfl
            rw [hi_eq, hsplit_eq] at hyi
            simp only [xp]
            grind

end FieldKernel

section OrderedFieldLemmas

variable {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem sq_nonneg (x : F) : 0 ≤ x * x := by
  rcases LinearOrder.trichotomy 0 x with hpos | rfl | hneg
  · exact Preorder.le_of_lt (OrderedRing.mul_pos hpos hpos)
  · grind
  · have hpos : 0 < (-x) * (-x) := by
      have hx : 0 < -x := by grind
      exact OrderedRing.mul_pos hx hx
    have heq : (-x) * (-x) = x * x := by grind
    rw [heq] at hpos
    exact Preorder.le_of_lt hpos

theorem sq_pos_of_ne_zero {x : F} (hx : x ≠ 0) : 0 < x * x := by
  rcases LinearOrder.trichotomy 0 x with hpos | rfl | hneg
  · exact OrderedRing.mul_pos hpos hpos
  · exact False.elim (hx rfl)
  · have hpos : 0 < -x := by grind
    have hmul : 0 < (-x) * (-x) := OrderedRing.mul_pos hpos hpos
    have heq : (-x) * (-x) = x * x := by grind
    rwa [heq] at hmul

theorem finSum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero =>
    simp only [finSum]
    grind
  | succ n ih =>
    simp only [finSum]
    have h1 : 0 ≤ finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      ih (fun i => h _)
    have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ := h _
    grind

theorem finSum_pos_of_exists_pos {n : Nat} {f : Fin n → F}
    (h0 : ∀ i : Fin n, 0 ≤ f i) (hex : ∃ i : Fin n, 0 < f i) :
    0 < finSum n f := by
  obtain ⟨i₀, hi₀⟩ := hex
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSum]
    by_cases hlast : i₀.val = n
    · have heq : i₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst heq
      have h1 : 0 ≤ finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        finSum_nonneg (fun i => h0 _)
      grind
    · have hlt : i₀.val < n := by omega
      have h1 : 0 < finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        ih (fun i => h0 _) ⟨i₀.val, hlt⟩ hi₀
      have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ := h0 _
      grind

theorem weighted_sum_sq_pos {n : Nat} {d x : Fin n → F}
    (hd : ∀ i : Fin n, 0 < d i) (hx : ∃ i : Fin n, x i ≠ 0) :
    0 < finSum n (fun i => d i * (x i * x i)) := by
  obtain ⟨i₀, hi₀⟩ := hx
  apply finSum_pos_of_exists_pos
  · intro i
    exact OrderedRing.mul_nonneg (Preorder.le_of_lt (hd i)) (sq_nonneg (x i))
  · refine ⟨i₀, ?_⟩
    exact OrderedRing.mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)

theorem sum_sq_pos {n : Nat} {x : Fin n → F} (hx : ∃ i : Fin n, x i ≠ 0) :
    0 < finSum n (fun i => x i * x i) := by
  have h := weighted_sum_sq_pos (d := fun _ => (1 : F)) (fun _ => OrderedRing.zero_lt_one) hx
  rwa [finSum_congr (fun i => Semiring.one_mul (x i * x i))] at h

/-- Master negative-inertia obstruction: if a functional `Q` on `F^D` is strictly negative on every
nonzero vector, and `m` homogeneous linear equations force `0 ≤ Q z`, then `D ≤ m`. -/
theorem negative_subspace_dimension_bound
    {D m : Nat} (Q : (Fin D → F) → F) (L : Fin m → Fin D → F)
    (hneg : ∀ z : Fin D → F, (∃ j : Fin D, z j ≠ 0) → Q z < 0)
    (hnonneg : ∀ z : Fin D → F,
      (∀ i : Fin m, finSum D (fun j => L i j * z j) = 0) → 0 ≤ Q z) :
    D ≤ m := by
  apply Classical.byContradiction
  intro hnot
  have hlt : m < D := by omega
  obtain ⟨z, hzne, hzker⟩ := homogeneous_system_nontrivial_kernel hlt L
  have hlt0 : Q z < 0 := hneg z hzne
  have hge0 : 0 ≤ Q z := hnonneg z hzker
  grind

/-- Two-functional-per-term negative-inertia bound: if `Q z = ∑_{t : Fin g} q_t z` is strictly
negative on `F^D \ {0}` and each summand `q_t` is nonnegative on the common kernel of two linear
forms `ℓ₁ t, ℓ₂ t`, then `D ≤ 2 * g`. -/
theorem sum_of_rank2_nonneg_bound
    {D g : Nat} (Q : (Fin D → F) → F) (qTerm : Fin g → (Fin D → F) → F)
    (ℓ₁ ℓ₂ : Fin g → Fin D → F)
    (hdecomp : ∀ z : Fin D → F, Q z = finSum g (fun t => qTerm t z))
    (hneg : ∀ z : Fin D → F, (∃ j : Fin D, z j ≠ 0) → Q z < 0)
    (hterm : ∀ (t : Fin g) (z : Fin D → F),
      finSum D (fun j => ℓ₁ t j * z j) = 0 →
      finSum D (fun j => ℓ₂ t j * z j) = 0 →
      0 ≤ qTerm t z) :
    D ≤ 2 * g := by
  let L : Fin (2 * g) → Fin D → F := fun i j =>
    let t : Fin g := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then ℓ₁ t j else ℓ₂ t j
  apply negative_subspace_dimension_bound Q L hneg
  intro z hz
  rw [hdecomp z]
  apply finSum_nonneg
  intro t
  apply hterm t z
  · have h0 := hz ⟨2 * t.val, by omega⟩
    have hdiv : (2 * t.val) / 2 = t.val := by omega
    have hmod : (2 * t.val) % 2 = 0 := by omega
    simpa only [L, hdiv, hmod, ↓reduceIte] using h0
  · have h1 := hz ⟨2 * t.val + 1, by omega⟩
    have hdiv : (2 * t.val + 1) / 2 = t.val := by omega
    have hmod : (2 * t.val + 1) % 2 = 1 := by omega
    have hne : ¬((2 * t.val + 1) % 2 = 0) := by omega
    simpa only [L, hdiv, hne, ↓reduceIte] using h1

theorem two_ne_zero : (2 : F) ≠ 0 := by
  have h1 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2 : (0 : F) < 1 + 1 := by grind
  grind

theorem two_pos : (0 : F) < 2 := by
  have h1 : (0 : F) < 1 := OrderedRing.zero_lt_one
  grind

end OrderedFieldLemmas

end GramObstructions
