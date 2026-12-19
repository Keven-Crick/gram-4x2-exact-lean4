-- SPDX-License-Identifier: Apache-2.0
import Init
import GramObstructions.LinearAlgebra

/-!
# Non-Commutative Block Gram Schemes and Skew-Wedge Decompositions

Defines Strassen-type bilinear Gram schemes over arbitrary commutative rings (general products
`U Vᵀ` with free transposes `V Uᵀ` plus an unrestricted finite budget of recursive squares `W Wᵀ`),
proves exact evaluation soundness on non-commuting block matrices of arbitrary block dimension `d`,
extracts the square-annihilating skew-symmetric wedge decomposition, and proves the rank-two
Kronecker-wedge nonnegativity lemma over ordered fields.
-/

namespace GramObstructions

open Std Lean.Grind

/-- A `(b × k)` block Gram scheme over a commutative ring `R` using `g` general products (with free
transposes) and `q` recursive squares. -/
structure GramScheme (R : Type u) [CommRing R] (b k g q : Nat) where
  /-- Left linear-form coefficients of the `g` general products. -/
  u : Fin g → Fin b → Fin k → R
  /-- Right linear-form coefficients of the `g` general products. -/
  v : Fin g → Fin b → Fin k → R
  /-- Linear-form coefficients of the `q` recursive squares. -/
  w : Fin q → Fin b → Fin k → R
  /-- Output weights on forward products `U_t V_tᵀ` in output block `(r, s)`. -/
  f : Fin g → Fin b → Fin b → R
  /-- Output weights on transposed products `V_t U_tᵀ` in output block `(r, s)`. -/
  fRev : Fin g → Fin b → Fin b → R
  /-- Output weights on recursive squares `W_ℓ W_ℓᵀ` in output block `(r, s)`. -/
  hSq : Fin q → Fin b → Fin b → R
  /-- Exact coefficient identity on every ordered pair of input blocks `(r₁, c₁), (r₂, c₂)`. -/
  valid : ∀ (r s r₁ r₂ : Fin b) (c₁ c₂ : Fin k),
    finSum g (fun t =>
      f t r s * u t r₁ c₁ * v t r₂ c₂ +
      fRev t r s * v t r₁ c₁ * u t r₂ c₂) +
    finSum q (fun ℓ =>
      hSq ℓ r s * w ℓ r₁ c₁ * w ℓ r₂ c₂) =
    if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then 1 else 0

/-- Strict ternary predicate `x ∈ {-1, 0, 1}` on integers. -/
def isTernaryInt (x : Int) : Prop := x = -1 ∨ x = 0 ∨ x = 1

/-- Every linear-form and output-recombination coefficient of `S` lies in `{-1, 0, 1}`. -/
def IsTernaryScheme {b k g q : Nat} (S : GramScheme Int b k g q) : Prop :=
  (∀ t r c, isTernaryInt (S.u t r c) ∧ isTernaryInt (S.v t r c)) ∧
  (∀ ℓ r c, isTernaryInt (S.w ℓ r c)) ∧
  (∀ t r s, isTernaryInt (S.f t r s) ∧ isTernaryInt (S.fRev t r s)) ∧
  (∀ ℓ r s, isTernaryInt (S.hSq ℓ r s))

section IntCastScheme

variable {R : Type u} [CommRing R]

attribute [local instance] Ring.intCast

private theorem finSum_intCast {n : Nat} (f : Fin n → Int) :
    ((finSum n f : Int) : R) = finSum n (fun i => ((f i : Int) : R)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact Ring.intCast_zero
  | succ n ih =>
    simp only [finSum]
    rw [Ring.intCast_add, ih]

/-- Cast an integer Gram scheme into any commutative ring `R` (e.g. `Rat` or any ordered field). -/
def GramScheme.ofInt {b k g q : Nat} (S : GramScheme Int b k g q) : GramScheme R b k g q where
  u t r c := (S.u t r c : R)
  v t r c := (S.v t r c : R)
  w ℓ r c := (S.w ℓ r c : R)
  f t r s := (S.f t r s : R)
  fRev t r s := (S.fRev t r s : R)
  hSq ℓ r s := (S.hSq ℓ r s : R)
  valid r s r₁ r₂ c₁ c₂ := by
    have hZ := S.valid r s r₁ r₂ c₁ c₂
    have hCast : ((finSum g (fun t =>
        S.f t r s * S.u t r₁ c₁ * S.v t r₂ c₂ +
        S.fRev t r s * S.v t r₁ c₁ * S.u t r₂ c₂) +
      finSum q (fun ℓ =>
        S.hSq ℓ r s * S.w ℓ r₁ c₁ * S.w ℓ r₂ c₂) : Int) : R) =
      (((if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (1 : Int) else 0) : Int) : R) :=
      congrArg (fun z : Int => (z : R)) hZ
    rw [Ring.intCast_add, finSum_intCast, finSum_intCast] at hCast
    have h1 : finSum g (fun i =>
        ((S.f i r s * S.u i r₁ c₁ * S.v i r₂ c₂ +
          S.fRev i r s * S.v i r₁ c₁ * S.u i r₂ c₂ : Int) : R)) =
      finSum g (fun t =>
        (S.f t r s : R) * (S.u t r₁ c₁ : R) * (S.v t r₂ c₂ : R) +
        (S.fRev t r s : R) * (S.v t r₁ c₁ : R) * (S.u t r₂ c₂ : R)) := by
      apply finSum_congr
      intro t
      simp only [Ring.intCast_add, Ring.intCast_mul]
    have h2 : finSum q (fun i =>
        ((S.hSq i r s * S.w i r₁ c₁ * S.w i r₂ c₂ : Int) : R)) =
      finSum q (fun ℓ =>
        (S.hSq ℓ r s : R) * (S.w ℓ r₁ c₁ : R) * (S.w ℓ r₂ c₂ : R)) := by
      apply finSum_congr
      intro ℓ
      simp only [Ring.intCast_mul]
    rw [h1, h2] at hCast
    by_cases hcond : r₁ = r ∧ r₂ = s ∧ c₁ = c₂
    · have hZ' : (if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (1 : Int) else 0) = 1 := by grind
      have hR' : (if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (1 : R) else 0) = 1 := by grind
      rw [hZ', Ring.intCast_one] at hCast
      rw [hR']
      exact hCast
    · have hZ' : (if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (1 : Int) else 0) = 0 := by grind
      have hR' : (if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (1 : R) else 0) = 0 := by grind
      rw [hZ', Ring.intCast_zero] at hCast
      rw [hR']
      exact hCast

end IntCastScheme

section BlockMatrixSemantics

variable {R : Type u} [CommRing R]

/-- `d × d` matrix over `R` (non-commuting for `d ≥ 2`). -/
abbrev BlockMat (R : Type u) (d : Nat) := Fin d → Fin d → R

/-- Matrix product `M Nᵀ` of two `d × d` blocks (`(M Nᵀ)_{i,j} = ∑_h M_{i,h} N_{j,h}`). -/
def blockMulTranspose {d : Nat} (M N : BlockMat R d) : BlockMat R d :=
  fun i j => finSum d (fun h => M i h * N j h)

/-- Matrix transpose `Mᵀ`. -/
def blockTranspose {d : Nat} (M : BlockMat R d) : BlockMat R d :=
  fun i j => M j i

/-- Linear combination of input blocks `∑_{r,c} α_{r,c} X_{r,c}`. -/
def evalLinearForm {b k d : Nat} (α : Fin b → Fin k → R)
    (X : Fin b → Fin k → BlockMat R d) : BlockMat R d :=
  fun i j => finSum b (fun r => finSum k (fun c => α r c * X r c i j))

/-- Evaluate block `(r, s)` of a `GramScheme` on a `b × k` grid of `d × d` matrices `X` using `g`
general products `U_t V_tᵀ` (plus their free transposes) and `q` recursive squares `W_ℓ W_ℓᵀ`. -/
def evalSchemeOutput {b k g q d : Nat} (S : GramScheme R b k g q)
    (X : Fin b → Fin k → BlockMat R d) (r s : Fin b) : BlockMat R d :=
  let P : Fin g → BlockMat R d := fun t =>
    blockMulTranspose (evalLinearForm (S.u t) X) (evalLinearForm (S.v t) X)
  let Q : Fin q → BlockMat R d := fun ℓ =>
    blockMulTranspose (evalLinearForm (S.w ℓ) X) (evalLinearForm (S.w ℓ) X)
  fun i j =>
    finSum g (fun t => S.f t r s * P t i j + S.fRev t r s * (blockTranspose (P t)) i j) +
    finSum q (fun ℓ => S.hSq ℓ r s * Q ℓ i j)

/-- Exact `(r, s)` block of `A Aᵀ`, i.e., `∑_{c : Fin k} X_{r,c} X_{s,c}ᵀ`. -/
def exactBlockGram {b k d : Nat} (X : Fin b → Fin k → BlockMat R d)
    (r s : Fin b) : BlockMat R d :=
  fun i j => finSum k (fun c => blockMulTranspose (X r c) (X s c) i j)

private theorem expand_bilinear_blocks {b k d : Nat} (α β : Fin b → Fin k → R)
    (X : Fin b → Fin k → BlockMat R d) (wgt : R) (i j : Fin d) (h : Fin d) :
    wgt * (evalLinearForm α X i h * evalLinearForm β X j h) =
      finSum b (fun r₁ => finSum k (fun c₁ =>
        finSum b (fun r₂ => finSum k (fun c₂ =>
          (wgt * α r₁ c₁ * β r₂ c₂) * (X r₁ c₁ i h * X r₂ c₂ j h))))) := by
  simp only [evalLinearForm]
  rw [← finSum_mul_right, ← finSum_mul_left]
  apply finSum_congr
  intro r₁
  rw [← finSum_mul_right, ← finSum_mul_left]
  apply finSum_congr
  intro c₁
  rw [← finSum_mul_left, ← finSum_mul_left]
  apply finSum_congr
  intro r₂
  rw [← finSum_mul_left, ← finSum_mul_left]
  apply finSum_congr
  intro c₂
  grind

/-- Every valid `GramScheme R b k g q` computes the exact block Gram matrix `A Aᵀ` for arbitrary
non-commuting `d × d` blocks `X` of any dimension `d`. -/
theorem scheme_computes_block_gram {b k g q d : Nat} (S : GramScheme R b k g q)
    (X : Fin b → Fin k → BlockMat R d) (r s : Fin b) (i j : Fin d) :
    evalSchemeOutput S X r s i j = exactBlockGram X r s i j := by
  simp only [evalSchemeOutput, exactBlockGram, blockMulTranspose, blockTranspose]
  have hGen : finSum g (fun t =>
      S.f t r s * finSum d (fun h => evalLinearForm (S.u t) X i h * evalLinearForm (S.v t) X j h) +
      S.fRev t r s * finSum d (fun h => evalLinearForm (S.u t) X j h * evalLinearForm (S.v t) X i h)) =
      finSum d (fun h => finSum b (fun r₁ => finSum k (fun c₁ => finSum b (fun r₂ => finSum k (fun c₂ =>
        finSum g (fun t =>
          S.f t r s * S.u t r₁ c₁ * S.v t r₂ c₂ +
          S.fRev t r s * S.v t r₁ c₁ * S.u t r₂ c₂) *
        (X r₁ c₁ i h * X r₂ c₂ j h)))))) := by
    have step1 : finSum g (fun t =>
        S.f t r s * finSum d (fun h => evalLinearForm (S.u t) X i h * evalLinearForm (S.v t) X j h) +
        S.fRev t r s * finSum d (fun h => evalLinearForm (S.u t) X j h * evalLinearForm (S.v t) X i h)) =
        finSum g (fun t => finSum d (fun h =>
          S.f t r s * (evalLinearForm (S.u t) X i h * evalLinearForm (S.v t) X j h) +
          S.fRev t r s * (evalLinearForm (S.v t) X i h * evalLinearForm (S.u t) X j h))) := by
      apply finSum_congr
      intro t
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      apply finSum_congr
      intro h
      grind
    rw [step1, finSum_comm g d]
    apply finSum_congr
    intro h
    have step2 : finSum g (fun t =>
        S.f t r s * (evalLinearForm (S.u t) X i h * evalLinearForm (S.v t) X j h) +
        S.fRev t r s * (evalLinearForm (S.v t) X i h * evalLinearForm (S.u t) X j h)) =
        finSum g (fun t => finSum b (fun r₁ => finSum k (fun c₁ => finSum b (fun r₂ => finSum k (fun c₂ =>
          (S.f t r s * S.u t r₁ c₁ * S.v t r₂ c₂ +
           S.fRev t r s * S.v t r₁ c₁ * S.u t r₂ c₂) *
          (X r₁ c₁ i h * X r₂ c₂ j h)))))) := by
      apply finSum_congr
      intro t
      rw [expand_bilinear_blocks (S.u t) (S.v t) X (S.f t r s) i j h,
          expand_bilinear_blocks (S.v t) (S.u t) X (S.fRev t r s) i j h,
          ← finSum_add]
      apply finSum_congr; intro r₁
      rw [← finSum_add]; apply finSum_congr; intro c₁
      rw [← finSum_add]; apply finSum_congr; intro r₂
      rw [← finSum_add]; apply finSum_congr; intro c₂
      grind
    rw [step2, finSum_comm g b]
    apply finSum_congr; intro r₁
    rw [finSum_comm g k]; apply finSum_congr; intro c₁
    rw [finSum_comm g b]; apply finSum_congr; intro r₂
    rw [finSum_comm g k]; apply finSum_congr; intro c₂
    rw [← finSum_mul_right]
  have hSqPart : finSum q (fun ℓ =>
      S.hSq ℓ r s * finSum d (fun h => evalLinearForm (S.w ℓ) X i h * evalLinearForm (S.w ℓ) X j h)) =
      finSum d (fun h => finSum b (fun r₁ => finSum k (fun c₁ => finSum b (fun r₂ => finSum k (fun c₂ =>
        finSum q (fun ℓ => S.hSq ℓ r s * S.w ℓ r₁ c₁ * S.w ℓ r₂ c₂) *
        (X r₁ c₁ i h * X r₂ c₂ j h)))))) := by
    have step1 : finSum q (fun ℓ =>
        S.hSq ℓ r s * finSum d (fun h => evalLinearForm (S.w ℓ) X i h * evalLinearForm (S.w ℓ) X j h)) =
        finSum q (fun ℓ => finSum d (fun h =>
          S.hSq ℓ r s * (evalLinearForm (S.w ℓ) X i h * evalLinearForm (S.w ℓ) X j h))) :=
      finSum_congr (fun ℓ => (finSum_mul_left d _ _).symm)
    rw [step1, finSum_comm q d]
    apply finSum_congr; intro h
    have step2 : finSum q (fun ℓ =>
        S.hSq ℓ r s * (evalLinearForm (S.w ℓ) X i h * evalLinearForm (S.w ℓ) X j h)) =
        finSum q (fun ℓ => finSum b (fun r₁ => finSum k (fun c₁ => finSum b (fun r₂ => finSum k (fun c₂ =>
          (S.hSq ℓ r s * S.w ℓ r₁ c₁ * S.w ℓ r₂ c₂) *
          (X r₁ c₁ i h * X r₂ c₂ j h)))))) :=
      finSum_congr (fun ℓ => expand_bilinear_blocks (S.w ℓ) (S.w ℓ) X (S.hSq ℓ r s) i j h)
    rw [step2, finSum_comm q b]
    apply finSum_congr; intro r₁
    rw [finSum_comm q k]; apply finSum_congr; intro c₁
    rw [finSum_comm q b]; apply finSum_congr; intro r₂
    rw [finSum_comm q k]; apply finSum_congr; intro c₂
    rw [← finSum_mul_right]
  rw [hGen, hSqPart, ← finSum_add]
  have hCollapse : ∀ h : Fin d,
      finSum b (fun r₁ => finSum k (fun c₁ => finSum b (fun r₂ => finSum k (fun c₂ =>
        finSum g (fun t =>
          S.f t r s * S.u t r₁ c₁ * S.v t r₂ c₂ +
          S.fRev t r s * S.v t r₁ c₁ * S.u t r₂ c₂) * (X r₁ c₁ i h * X r₂ c₂ j h))))) +
      finSum b (fun r₁ => finSum k (fun c₁ => finSum b (fun r₂ => finSum k (fun c₂ =>
        finSum q (fun ℓ => S.hSq ℓ r s * S.w ℓ r₁ c₁ * S.w ℓ r₂ c₂) *
        (X r₁ c₁ i h * X r₂ c₂ j h))))) =
      finSum k (fun c => X r c i h * X s c j h) := by
    intro h
    rw [← finSum_add]
    have hInner : ∀ r₁ : Fin b,
        finSum k (fun c₁ => finSum b (fun r₂ => finSum k (fun c₂ =>
          finSum g (fun t =>
            S.f t r s * S.u t r₁ c₁ * S.v t r₂ c₂ +
            S.fRev t r s * S.v t r₁ c₁ * S.u t r₂ c₂) * (X r₁ c₁ i h * X r₂ c₂ j h)))) +
        finSum k (fun c₁ => finSum b (fun r₂ => finSum k (fun c₂ =>
          finSum q (fun ℓ => S.hSq ℓ r s * S.w ℓ r₁ c₁ * S.w ℓ r₂ c₂) *
          (X r₁ c₁ i h * X r₂ c₂ j h)))) =
        if r₁ = r then finSum k (fun c₁ => X r c₁ i h * X s c₁ j h) else 0 := by
      intro r₁
      rw [← finSum_add]
      by_cases hr₁ : r₁ = r
      · subst hr₁
        simp only [↓reduceIte]
        apply finSum_congr
        intro c₁
        rw [← finSum_add]
        rw [finSum_eq_single s]
        · rw [← finSum_add, finSum_eq_single c₁]
          · have hv := S.valid r₁ s r₁ s c₁ c₁
            grind
          · intro c₂ hc₂
            have hv := S.valid r₁ s r₁ s c₁ c₂
            grind
        · intro r₂ hr₂
          rw [← finSum_add, finSum_congr (g := fun _ => 0)]
          · exact finSum_zero k
          · intro c₂
            have hv := S.valid r₁ s r₁ r₂ c₁ c₂
            grind
      · simp only [hr₁, ↓reduceIte]
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero k
        · intro c₁
          rw [← finSum_add, finSum_congr (g := fun _ => 0)]
          · exact finSum_zero b
          · intro r₂
            rw [← finSum_add, finSum_congr (g := fun _ => 0)]
            · exact finSum_zero k
            · intro c₂
              have hv := S.valid r s r₁ r₂ c₁ c₂
              grind
    rw [finSum_congr hInner, finSum_eq_single r]
    · simp only [↓reduceIte]
    · intro r₁ hr₁
      simp only [hr₁, ↓reduceIte]
  rw [finSum_congr hCollapse, finSum_comm d k]

end BlockMatrixSemantics

section SkewReduction

/-- Standard elementary skew-symmetric basis entry `(K_{r,s})_{r₁,r₂} = δ_{r₁,r} δ_{r₂,s} - δ_{r₁,s} δ_{r₂,r}`. -/
def skewBasis {R : Type u} [CommRing R] {b : Nat} (r s r₁ r₂ : Fin b) : R :=
  (if r₁ = r ∧ r₂ = s then 1 else 0) - (if r₁ = s ∧ r₂ = r then 1 else 0)

/-- Weighted skew-wedge decomposition of `K_{r,s} ⊗ diag(d)` into `g` tensor products `C_t ⊗ (u_t ∧ v_t)`.
Every `GramScheme R b k g q` induces a `WeightedSkewDecomp` with unit weights `d = 1`, eliminating
all `q` recursive squares regardless of how large `q` is. -/
structure WeightedSkewDecomp (R : Type u) [CommRing R] (b k g : Nat) where
  /-- Column weights `d_c` (`d_c = 1` for the standard Gram problem, `d_c > 0` after unnormalized
      orthogonal subspace projection). -/
  d : Fin k → R
  /-- Skew-symmetric `b × b` output coefficient matrices `C_t`. -/
  C : Fin g → Fin b → Fin b → R
  /-- Left input linear forms `u_t`. -/
  u : Fin g → Fin b → Fin k → R
  /-- Right input linear forms `v_t`. -/
  v : Fin g → Fin b → Fin k → R
  /-- `C_t` has zero diagonal. -/
  skew_diag : ∀ (t : Fin g) (r : Fin b), C t r r = 0
  /-- `C_t` is skew-symmetric. -/
  skew_symm : ∀ (t : Fin g) (r s : Fin b), C t s r = -C t r s
  /-- Exact skew-wedge identity on all `r, s, r₁, r₂ : Fin b` and `c₁, c₂ : Fin k`. -/
  decomp : ∀ (r s r₁ r₂ : Fin b) (c₁ c₂ : Fin k),
    finSum g (fun t =>
      C t r s * (u t r₁ c₁ * v t r₂ c₂ - v t r₁ c₁ * u t r₂ c₂)) =
    skewBasis r s r₁ r₂ * (if c₁ = c₂ then d c₁ else 0)

/-- Skew-symmetrizing any `GramScheme R b k g q` eliminates all `q` recursive squares and yields an
exact `WeightedSkewDecomp` with unit column weights `d c = 1`. -/
def GramScheme.toSkewDecomp {R : Type u} [CommRing R] {b k g q : Nat}
    (S : GramScheme R b k g q) : WeightedSkewDecomp R b k g where
  d _ := 1
  C t r s :=
    if r.val < s.val then S.f t r s - S.fRev t r s
    else if s.val < r.val then -(S.f t s r - S.fRev t s r)
    else 0
  u := S.u
  v := S.v
  skew_diag t r := by
    simp only [Nat.lt_irrefl, ↓reduceIte]
  skew_symm t r s := by
    by_cases hrs : r.val < s.val
    · have hnot : ¬(s.val < r.val) := by omega
      simp only [hrs, hnot, ↓reduceIte]
    · by_cases hsr : s.val < r.val
      · simp only [hrs, hsr, ↓reduceIte]
        grind
      · simp only [hrs, hsr, ↓reduceIte]
        grind
  decomp r s r₁ r₂ c₁ c₂ := by
    have rawDiff : ∀ a b' : Fin b,
        finSum g (fun t =>
          (S.f t a b' - S.fRev t a b') *
          (S.u t r₁ c₁ * S.v t r₂ c₂ - S.v t r₁ c₁ * S.u t r₂ c₂)) =
        (if r₁ = a ∧ r₂ = b' ∧ c₁ = c₂ then (1 : R) else 0) -
        (if r₂ = a ∧ r₁ = b' ∧ c₂ = c₁ then (1 : R) else 0) := by
      intro a b'
      have h1 := S.valid a b' r₁ r₂ c₁ c₂
      have h2 := S.valid a b' r₂ r₁ c₂ c₁
      have hsub :
          (finSum g (fun t =>
            S.f t a b' * S.u t r₁ c₁ * S.v t r₂ c₂ +
            S.fRev t a b' * S.v t r₁ c₁ * S.u t r₂ c₂) +
          finSum q (fun ℓ => S.hSq ℓ a b' * S.w ℓ r₁ c₁ * S.w ℓ r₂ c₂)) -
          (finSum g (fun t =>
            S.f t a b' * S.u t r₂ c₂ * S.v t r₁ c₁ +
            S.fRev t a b' * S.v t r₂ c₂ * S.u t r₁ c₁) +
          finSum q (fun ℓ => S.hSq ℓ a b' * S.w ℓ r₂ c₂ * S.w ℓ r₁ c₁)) =
          (if r₁ = a ∧ r₂ = b' ∧ c₁ = c₂ then (1 : R) else 0) -
          (if r₂ = a ∧ r₁ = b' ∧ c₂ = c₁ then (1 : R) else 0) := by
        rw [h1, h2]
      have hsqCancel :
          finSum q (fun ℓ => S.hSq ℓ a b' * S.w ℓ r₁ c₁ * S.w ℓ r₂ c₂) =
          finSum q (fun ℓ => S.hSq ℓ a b' * S.w ℓ r₂ c₂ * S.w ℓ r₁ c₁) :=
        finSum_congr (fun _ => by grind)
      have hgenCombine :
          finSum g (fun t =>
            S.f t a b' * S.u t r₁ c₁ * S.v t r₂ c₂ +
            S.fRev t a b' * S.v t r₁ c₁ * S.u t r₂ c₂) -
          finSum g (fun t =>
            S.f t a b' * S.u t r₂ c₂ * S.v t r₁ c₁ +
            S.fRev t a b' * S.v t r₂ c₂ * S.u t r₁ c₁) =
          finSum g (fun t =>
            (S.f t a b' - S.fRev t a b') *
            (S.u t r₁ c₁ * S.v t r₂ c₂ - S.v t r₁ c₁ * S.u t r₂ c₂)) := by
        rw [← finSum_sub]
        exact finSum_congr (fun _ => by grind)
      rw [hsqCancel] at hsub
      have h3 :
          finSum g (fun t =>
            S.f t a b' * S.u t r₁ c₁ * S.v t r₂ c₂ +
            S.fRev t a b' * S.v t r₁ c₁ * S.u t r₂ c₂) -
          finSum g (fun t =>
            S.f t a b' * S.u t r₂ c₂ * S.v t r₁ c₁ +
            S.fRev t a b' * S.v t r₂ c₂ * S.u t r₁ c₁) =
          (if r₁ = a ∧ r₂ = b' ∧ c₁ = c₂ then (1 : R) else 0) -
          (if r₂ = a ∧ r₁ = b' ∧ c₂ = c₁ then (1 : R) else 0) := by
        grind
      rwa [hgenCombine] at h3
    by_cases hrs : r.val < s.val
    · simp only [hrs, ↓reduceIte]
      rw [rawDiff r s]
      simp only [skewBasis]
      have hne : r ≠ s := fun he => by subst he; exact Nat.lt_irrefl _ hrs
      grind
    · by_cases hsr : s.val < r.val
      · simp only [hrs, hsr, ↓reduceIte]
        have hneg : finSum g (fun t =>
            -(S.f t s r - S.fRev t s r) *
            (S.u t r₁ c₁ * S.v t r₂ c₂ - S.v t r₁ c₁ * S.u t r₂ c₂)) =
            -finSum g (fun t =>
              (S.f t s r - S.fRev t s r) *
              (S.u t r₁ c₁ * S.v t r₂ c₂ - S.v t r₁ c₁ * S.u t r₂ c₂)) := by
          rw [← finSum_neg]
          exact finSum_congr (fun _ => by grind)
        rw [hneg, rawDiff s r]
        simp only [skewBasis]
        have hne : r ≠ s := fun he => by subst he; exact Nat.lt_irrefl _ hsr
        grind
      · have heq : r = s := Fin.ext (by omega)
        subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, skewBasis]
        rw [finSum_congr (g := fun _ => 0)]
        · rw [finSum_zero]
          grind
        · intro _
          grind

end SkewReduction

section WedgeInertia

/-- Every `3 × 3` skew-symmetric matrix `C` over any field `F` factors rationally as a single simple
bivector `p ∧ q` (`C i j = p i * q j - q i * p j`), with zero square roots required. -/
theorem skew3_to_wedge {F : Type u} [Field F] (C : Fin 3 → Fin 3 → F)
    (hdiag : ∀ i : Fin 3, C i i = 0)
    (hskew : ∀ i j : Fin 3, C j i = -C i j) :
    ∃ p q : Fin 3 → F, ∀ i j : Fin 3, C i j = p i * q j - q i * p j := by
  let f0 : Fin 3 := ⟨0, by decide⟩
  let f1 : Fin 3 := ⟨1, by decide⟩
  let f2 : Fin 3 := ⟨2, by decide⟩
  have h00 := hdiag f0
  have h11 := hdiag f1
  have h22 := hdiag f2
  have h10 := hskew f0 f1
  have h20 := hskew f0 f2
  have h21 := hskew f1 f2
  by_cases h01 : C f0 f1 ≠ 0
  · let p : Fin 3 → F := fun i =>
      match i.val with
      | 0 => 1
      | 1 => 0
      | _ => -(C f1 f2) / C f0 f1
    let q : Fin 3 → F := fun i =>
      match i.val with
      | 0 => 0
      | 1 => C f0 f1
      | _ => C f0 f2
    refine ⟨p, q, ?_⟩
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      dsimp only [p, q]
      change C _ _ = _
      grind
    | i + 3, _ => omega
    | _, j + 3 => omega
  · have h01z : C f0 f1 = 0 := Classical.not_not.mp h01
    let p : Fin 3 → F := fun i =>
      match i.val with
      | 0 => 0
      | 1 => 0
      | _ => -1
    let q : Fin 3 → F := fun i =>
      match i.val with
      | 0 => C f0 f2
      | 1 => C f1 f2
      | _ => 0
    refine ⟨p, q, ?_⟩
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      dsimp only [p, q]
      change C _ _ = _
      grind
    | i + 3, _ => omega
    | _, j + 3 => omega

section OrderedWedge

/-- Bilinear pairing `⟨p ⊗ u, Z⟩ = ∑_{i : Fin m} ∑_{a : Fin n} p i * u a * Z i a`. -/
def pairTensor {F : Type u} [CommRing F] {m n : Nat}
    (p : Fin m → F) (u : Fin n → F) (Z : Fin m → Fin n → F) : F :=
  finSum m (fun i => finSum n (fun a => p i * u a * Z i a))

/-- Quadratic form of a Kronecker product `(p ∧ q) ⊗ (u ∧ v)` evaluated on `Z : Fin m → Fin n → F`:
`∑_{i,j,a,b} (p_i q_j - q_i p_j)(u_a v_b - v_a u_b) Z_{i,a} Z_{j,b} = 2 (⟨p⊗u,Z⟩⟨q⊗v,Z⟩ - ⟨p⊗v,Z⟩⟨q⊗u,Z⟩)`. -/
theorem wedge_kron_wedge_quadratic {F : Type u} [CommRing F] {m n : Nat}
    (p q : Fin m → F) (u v : Fin n → F) (Z : Fin m → Fin n → F) :
    finSum m (fun i => finSum m (fun j => finSum n (fun a => finSum n (fun b =>
      (p i * q j - q i * p j) * (u a * v b - v a * u b) * Z i a * Z j b)))) =
    2 * (pairTensor p u Z * pairTensor q v Z - pairTensor p v Z * pairTensor q u Z) := by
  have factorTerm : ∀ (x y : Fin m → F) (α β : Fin n → F),
      finSum m (fun i => finSum m (fun j => finSum n (fun a => finSum n (fun b =>
        (x i * α a * Z i a) * (y j * β b * Z j b))))) =
      pairTensor x α Z * pairTensor y β Z := by
    intro x y α β
    simp only [pairTensor]
    rw [← finSum_mul_right]
    apply finSum_congr; intro i
    rw [finSum_comm m n, ← finSum_mul_right]
    apply finSum_congr; intro a
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    rw [← finSum_mul_left]
  have expandInner :
      finSum m (fun i => finSum m (fun j => finSum n (fun a => finSum n (fun b =>
        (p i * q j - q i * p j) * (u a * v b - v a * u b) * Z i a * Z j b)))) =
      finSum m (fun i => finSum m (fun j => finSum n (fun a => finSum n (fun b =>
        (p i * u a * Z i a) * (q j * v b * Z j b))))) -
      finSum m (fun i => finSum m (fun j => finSum n (fun a => finSum n (fun b =>
        (p i * v a * Z i a) * (q j * u b * Z j b))))) -
      finSum m (fun i => finSum m (fun j => finSum n (fun a => finSum n (fun b =>
        (q i * u a * Z i a) * (p j * v b * Z j b))))) +
      finSum m (fun i => finSum m (fun j => finSum n (fun a => finSum n (fun b =>
        (q i * v a * Z i a) * (p j * u b * Z j b))))) := by
    rw [← finSum_sub, ← finSum_sub, ← finSum_add]
    apply finSum_congr; intro i
    rw [← finSum_sub, ← finSum_sub, ← finSum_add]
    apply finSum_congr; intro j
    rw [← finSum_sub, ← finSum_sub, ← finSum_add]
    apply finSum_congr; intro a
    rw [← finSum_sub, ← finSum_sub, ← finSum_add]
    apply finSum_congr; intro b
    grind
  rw [expandInner, factorTerm p q u v, factorTerm p q v u, factorTerm q p u v, factorTerm q p v u]
  grind

/-- On the common kernel of the two linear functionals `⟨p⊗u,Z⟩ - ⟨q⊗v,Z⟩ = 0` and
`⟨p⊗v,Z⟩ + ⟨q⊗u,Z⟩ = 0`, the Kronecker-wedge quadratic form equals `2 (⟨p⊗u,Z⟩² + ⟨p⊗v,Z⟩²) ≥ 0`. -/
theorem wedge_kron_wedge_nonneg_of_eqs
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {m n : Nat} (p q : Fin m → F) (u v : Fin n → F) (Z : Fin m → Fin n → F)
    (h1 : pairTensor p u Z - pairTensor q v Z = 0)
    (h2 : pairTensor p v Z + pairTensor q u Z = 0) :
    0 ≤ finSum m (fun i => finSum m (fun j => finSum n (fun a => finSum n (fun b =>
      (p i * q j - q i * p j) * (u a * v b - v a * u b) * Z i a * Z j b)))) := by
  rw [wedge_kron_wedge_quadratic]
  have heq : 2 * (pairTensor p u Z * pairTensor q v Z - pairTensor p v Z * pairTensor q u Z) =
      2 * (pairTensor p u Z * pairTensor p u Z + pairTensor p v Z * pairTensor p v Z) := by
    grind
  rw [heq]
  have hs1 : 0 ≤ pairTensor p u Z * pairTensor p u Z := sq_nonneg _
  have hs2 : 0 ≤ pairTensor p v Z * pairTensor p v Z := sq_nonneg _
  have h2pos : (0 : F) ≤ 2 := Preorder.le_of_lt two_pos
  exact OrderedRing.mul_nonneg h2pos (by grind)

/-- Linearized pull-back of `pairTensor` along any linear parameterization `embed : (Fin D → F) → Fin m → Fin n → F`
given by basis tensors `E : Fin D → Fin m → Fin n → F`. -/
theorem pairTensor_linear_param {F : Type u} [CommRing F] {D m n : Nat}
    (E : Fin D → Fin m → Fin n → F) (p : Fin m → F) (u : Fin n → F) (z : Fin D → F) :
    pairTensor p u (fun i a => finSum D (fun j => E j i a * z j)) =
    finSum D (fun j => pairTensor p u (E j) * z j) := by
  simp only [pairTensor]
  have step1 : finSum m (fun i => finSum n (fun a =>
      p i * u a * finSum D (fun j => E j i a * z j))) =
      finSum m (fun i => finSum n (fun a => finSum D (fun j =>
        (p i * u a * E j i a) * z j))) := by
    apply finSum_congr; intro i
    apply finSum_congr; intro a
    rw [← finSum_mul_left]
    exact finSum_congr (fun _ => by grind)
  rw [step1]
  have step2 : finSum m (fun i => finSum n (fun a => finSum D (fun j =>
      (p i * u a * E j i a) * z j))) =
      finSum m (fun i => finSum D (fun j => finSum n (fun a =>
        (p i * u a * E j i a) * z j))) :=
    finSum_congr (fun i => finSum_comm n D _)
  rw [step2, finSum_comm m D]
  apply finSum_congr; intro j
  rw [← finSum_mul_right]
  apply finSum_congr; intro i
  exact finSum_mul_right n _ (z j)

end OrderedWedge

end WedgeInertia

section CombinatorsAndBlockDiag

/-- Executable universal quantifier over `Fin n`. -/
def finAll : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => finAll n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && p ⟨n, Nat.lt_succ_self n⟩

theorem finAll_eq_true {n : Nat} {p : Fin n → Bool} (h : finAll n p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [finAll, Bool.and_eq_true] at h
    intro i
    by_cases hi : i.val = n
    · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      subst heq
      exact h.2
    · have hlt : i.val < n := by omega
      exact ih h.1 ⟨i.val, hlt⟩

/-- Boolean check for integer Gram scheme validity with target scaled by `scale`. -/
def checkIntGramValid (b k g q : Nat) (scale : Int)
    (u v : Fin g → Fin b → Fin k → Int)
    (w : Fin q → Fin b → Fin k → Int)
    (f fRev : Fin g → Fin b → Fin b → Int)
    (hSq : Fin q → Fin b → Fin b → Int) : Bool :=
  finAll b fun r => finAll b fun s => finAll b fun r₁ => finAll b fun r₂ =>
    finAll k fun c₁ => finAll k fun c₂ =>
      (finSum g (fun t =>
        let ft := f t r s
        let fu := if ft == 0 then 0 else ft * u t r₁ c₁
        let fr := fRev t r s
        let fv := if fr == 0 then 0 else fr * v t r₁ c₁
        (if fu == 0 then 0 else fu * v t r₂ c₂) +
        (if fv == 0 then 0 else fv * u t r₂ c₂)) +
      finSum q (fun ℓ =>
        let hs := hSq ℓ r s
        let hw := if hs == 0 then 0 else hs * w ℓ r₁ c₁
        if hw == 0 then 0 else hw * w ℓ r₂ c₂)) ==
      (if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then scale else 0)

private theorem shortMul3_eq (a b c : Int) :
    (let ab := if a == 0 then 0 else a * b
     if ab == 0 then 0 else ab * c) = a * b * c := by
  grind

theorem checkIntGramValid_sound {b k g q : Nat} {scale : Int}
    {u v : Fin g → Fin b → Fin k → Int}
    {w : Fin q → Fin b → Fin k → Int}
    {f fRev : Fin g → Fin b → Fin b → Int}
    {hSq : Fin q → Fin b → Fin b → Int}
    (h : checkIntGramValid b k g q scale u v w f fRev hSq = true) :
    ∀ (r s r₁ r₂ : Fin b) (c₁ c₂ : Fin k),
      finSum g (fun t =>
        f t r s * u t r₁ c₁ * v t r₂ c₂ +
        fRev t r s * v t r₁ c₁ * u t r₂ c₂) +
      finSum q (fun ℓ =>
        hSq ℓ r s * w ℓ r₁ c₁ * w ℓ r₂ c₂) =
      if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then scale else 0 := by
  intro r s r₁ r₂ c₁ c₂
  have h1 := finAll_eq_true h r
  have h2 := finAll_eq_true h1 s
  have h3 := finAll_eq_true h2 r₁
  have h4 := finAll_eq_true h3 r₂
  have h5 := finAll_eq_true h4 c₁
  have h6 := beq_iff_eq.mp (finAll_eq_true h5 c₂)
  rw [← h6]
  have hgEq : finSum g (fun t =>
      f t r s * u t r₁ c₁ * v t r₂ c₂ +
      fRev t r s * v t r₁ c₁ * u t r₂ c₂) =
    finSum g (fun t =>
      (let ft := f t r s
       let fu := if ft == 0 then 0 else ft * u t r₁ c₁
       if fu == 0 then 0 else fu * v t r₂ c₂) +
      (let fr := fRev t r s
       let fv := if fr == 0 then 0 else fr * v t r₁ c₁
       if fv == 0 then 0 else fv * u t r₂ c₂)) :=
    finSum_congr (fun t => by rw [shortMul3_eq, shortMul3_eq])
  have hqEq : finSum q (fun ℓ =>
      hSq ℓ r s * w ℓ r₁ c₁ * w ℓ r₂ c₂) =
    finSum q (fun ℓ =>
      let hs := hSq ℓ r s
      let hw := if hs == 0 then 0 else hs * w ℓ r₁ c₁
      if hw == 0 then 0 else hw * w ℓ r₂ c₂) :=
    finSum_congr (fun ℓ => (shortMul3_eq _ _ _).symm)
  rw [hgEq, hqEq]

def isTernaryBool (x : Int) : Bool := x == -1 || x == 0 || x == 1

theorem isTernaryBool_sound {x : Int} (h : isTernaryBool x = true) : isTernaryInt x := by
  unfold isTernaryBool at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  unfold isTernaryInt
  omega

/-- Boolean check that all coefficients of an integer `GramScheme` lie in `{-1, 0, 1}`. -/
def checkTernaryScheme {b k g q : Nat} (S : GramScheme Int b k g q) : Bool :=
  (finAll g fun t => finAll b fun r => finAll k fun c =>
    isTernaryBool (S.u t r c) && isTernaryBool (S.v t r c)) &&
  (finAll q fun ℓ => finAll b fun r => finAll k fun c =>
    isTernaryBool (S.w ℓ r c)) &&
  (finAll g fun t => finAll b fun r => finAll b fun s =>
    isTernaryBool (S.f t r s) && isTernaryBool (S.fRev t r s)) &&
  (finAll q fun ℓ => finAll b fun r => finAll b fun s =>
    isTernaryBool (S.hSq ℓ r s))

theorem checkTernaryScheme_sound {b k g q : Nat} {S : GramScheme Int b k g q}
    (h : checkTernaryScheme S = true) : IsTernaryScheme S := by
  unfold checkTernaryScheme at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hu, hw⟩, hf⟩, hsq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t r c
    have htc := finAll_eq_true (finAll_eq_true (finAll_eq_true hu t) r) c
    simp only [Bool.and_eq_true] at htc
    exact ⟨isTernaryBool_sound htc.1, isTernaryBool_sound htc.2⟩
  · intro ℓ r c
    exact isTernaryBool_sound (finAll_eq_true (finAll_eq_true (finAll_eq_true hw ℓ) r) c)
  · intro t r s
    have hts := finAll_eq_true (finAll_eq_true (finAll_eq_true hf t) r) s
    simp only [Bool.and_eq_true] at hts
    exact ⟨isTernaryBool_sound hts.1, isTernaryBool_sound hts.2⟩
  · intro ℓ r s
    exact isTernaryBool_sound (finAll_eq_true (finAll_eq_true (finAll_eq_true hsq ℓ) r) s)

/-- Empty `b × 0` Gram scheme (`0` general products, `0` recursive squares). -/
def GramScheme.empty {R : Type u} [CommRing R] (b : Nat) : GramScheme R b 0 0 0 where
  u t := Fin.elim0 t
  v t := Fin.elim0 t
  w ℓ := Fin.elim0 ℓ
  f t := Fin.elim0 t
  fRev t := Fin.elim0 t
  hSq ℓ := Fin.elim0 ℓ
  valid _ _ _ _ c₁ _ := Fin.elim0 c₁

theorem GramScheme.empty_ternary (b : Nat) : IsTernaryScheme (GramScheme.empty (R := Int) b) :=
  ⟨fun t => Fin.elim0 t, fun ℓ => Fin.elim0 ℓ, fun t => Fin.elim0 t, fun ℓ => Fin.elim0 ℓ⟩

/-- Cast column, general, and square dimensions of a `GramScheme` along arithmetic equalities. -/
def GramScheme.castCounts {R : Type u} [CommRing R] {b k k' g g' q q' : Nat}
    (S : GramScheme R b k g q) (hk : k = k') (hg : g = g') (hq : q = q') :
    GramScheme R b k' g' q' :=
  hk ▸ hg ▸ hq ▸ S

theorem GramScheme.castCounts_ternary {b k k' g g' q q' : Nat}
    {S : GramScheme Int b k g q} (hT : IsTernaryScheme S)
    (hk : k = k') (hg : g = g') (hq : q = q') :
    IsTernaryScheme (S.castCounts hk hg hq) := by
  subst hk; subst hg; subst hq; exact hT

/-- Horizontal column concatenation of a `b × k₁` Gram scheme and a `b × k₂` Gram scheme into a
`b × (k₁ + k₂)` Gram scheme, adding both general and recursive square counts. -/
def GramScheme.hcat {R : Type u} [CommRing R] {b k₁ k₂ g₁ g₂ q₁ q₂ : Nat}
    (S₁ : GramScheme R b k₁ g₁ q₁) (S₂ : GramScheme R b k₂ g₂ q₂) :
    GramScheme R b (k₁ + k₂) (g₁ + g₂) (q₁ + q₂) where
  u t r c :=
    if ht : t.val < g₁ then
      if hc : c.val < k₁ then S₁.u ⟨t.val, ht⟩ r ⟨c.val, hc⟩ else 0
    else
      if hc : c.val < k₁ then 0 else S₂.u ⟨t.val - g₁, by omega⟩ r ⟨c.val - k₁, by omega⟩
  v t r c :=
    if ht : t.val < g₁ then
      if hc : c.val < k₁ then S₁.v ⟨t.val, ht⟩ r ⟨c.val, hc⟩ else 0
    else
      if hc : c.val < k₁ then 0 else S₂.v ⟨t.val - g₁, by omega⟩ r ⟨c.val - k₁, by omega⟩
  w ℓ r c :=
    if hℓ : ℓ.val < q₁ then
      if hc : c.val < k₁ then S₁.w ⟨ℓ.val, hℓ⟩ r ⟨c.val, hc⟩ else 0
    else
      if hc : c.val < k₁ then 0 else S₂.w ⟨ℓ.val - q₁, by omega⟩ r ⟨c.val - k₁, by omega⟩
  f t r s :=
    if ht : t.val < g₁ then S₁.f ⟨t.val, ht⟩ r s else S₂.f ⟨t.val - g₁, by omega⟩ r s
  fRev t r s :=
    if ht : t.val < g₁ then S₁.fRev ⟨t.val, ht⟩ r s else S₂.fRev ⟨t.val - g₁, by omega⟩ r s
  hSq ℓ r s :=
    if hℓ : ℓ.val < q₁ then S₁.hSq ⟨ℓ.val, hℓ⟩ r s else S₂.hSq ⟨ℓ.val - q₁, by omega⟩ r s
  valid r s r₁ r₂ c₁ c₂ := by
    rw [finSum_split g₁ g₂, finSum_split q₁ q₂]
    have hgRight : ∀ j : Fin g₂, ¬(g₁ + j.val < g₁) := fun j => by omega
    have hgSub : ∀ j : Fin g₂, (⟨g₁ + j.val - g₁, by omega⟩ : Fin g₂) = j :=
      fun j => Fin.ext (by dsimp only; omega)
    have hqRight : ∀ j : Fin q₂, ¬(q₁ + j.val < q₁) := fun j => by omega
    have hqSub : ∀ j : Fin q₂, (⟨q₁ + j.val - q₁, by omega⟩ : Fin q₂) = j :=
      fun j => Fin.ext (by dsimp only; omega)
    by_cases hc₁ : c₁.val < k₁ <;> by_cases hc₂ : c₂.val < k₁
    · have gPart1 : finSum g₁ (fun i : Fin g₁ =>
          (if ht : i.val < g₁ then S₁.f ⟨i.val, ht⟩ r s else S₂.f ⟨i.val - g₁, by omega⟩ r s) *
          (if ht : i.val < g₁ then if hc : c₁.val < k₁ then S₁.u ⟨i.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.u ⟨i.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : i.val < g₁ then if hc : c₂.val < k₁ then S₁.v ⟨i.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.v ⟨i.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩) +
          (if ht : i.val < g₁ then S₁.fRev ⟨i.val, ht⟩ r s else S₂.fRev ⟨i.val - g₁, by omega⟩ r s) *
          (if ht : i.val < g₁ then if hc : c₁.val < k₁ then S₁.v ⟨i.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.v ⟨i.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : i.val < g₁ then if hc : c₂.val < k₁ then S₁.u ⟨i.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.u ⟨i.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) =
          finSum g₁ (fun i =>
            S₁.f i r s * S₁.u i r₁ ⟨c₁.val, hc₁⟩ * S₁.v i r₂ ⟨c₂.val, hc₂⟩ +
            S₁.fRev i r s * S₁.v i r₁ ⟨c₁.val, hc₁⟩ * S₁.u i r₂ ⟨c₂.val, hc₂⟩) :=
        finSum_congr (fun i => by simp only [i.isLt, hc₁, hc₂, ↓reduceDIte])
      have gPart2 : finSum g₂ (fun j : Fin g₂ =>
          (if ht : g₁ + j.val < g₁ then S₁.f ⟨g₁ + j.val, ht⟩ r s else S₂.f ⟨g₁ + j.val - g₁, by omega⟩ r s) *
          (if ht : g₁ + j.val < g₁ then if hc : c₁.val < k₁ then S₁.u ⟨g₁ + j.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.u ⟨g₁ + j.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : g₁ + j.val < g₁ then if hc : c₂.val < k₁ then S₁.v ⟨g₁ + j.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.v ⟨g₁ + j.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩) +
          (if ht : g₁ + j.val < g₁ then S₁.fRev ⟨g₁ + j.val, ht⟩ r s else S₂.fRev ⟨g₁ + j.val - g₁, by omega⟩ r s) *
          (if ht : g₁ + j.val < g₁ then if hc : c₁.val < k₁ then S₁.v ⟨g₁ + j.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.v ⟨g₁ + j.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : g₁ + j.val < g₁ then if hc : c₂.val < k₁ then S₁.u ⟨g₁ + j.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.u ⟨g₁ + j.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero g₂
        · intro j; simp only [hgRight j, hc₁, hc₂, ↓reduceDIte]; grind
      have qPart1 : finSum q₁ (fun i : Fin q₁ =>
          (if hℓ : i.val < q₁ then S₁.hSq ⟨i.val, hℓ⟩ r s else S₂.hSq ⟨i.val - q₁, by omega⟩ r s) *
          (if hℓ : i.val < q₁ then if hc : c₁.val < k₁ then S₁.w ⟨i.val, hℓ⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.w ⟨i.val - q₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if hℓ : i.val < q₁ then if hc : c₂.val < k₁ then S₁.w ⟨i.val, hℓ⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.w ⟨i.val - q₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) =
          finSum q₁ (fun i => S₁.hSq i r s * S₁.w i r₁ ⟨c₁.val, hc₁⟩ * S₁.w i r₂ ⟨c₂.val, hc₂⟩) :=
        finSum_congr (fun i => by simp only [i.isLt, hc₁, hc₂, ↓reduceDIte])
      have qPart2 : finSum q₂ (fun j : Fin q₂ =>
          (if hℓ : q₁ + j.val < q₁ then S₁.hSq ⟨q₁ + j.val, hℓ⟩ r s else S₂.hSq ⟨q₁ + j.val - q₁, by omega⟩ r s) *
          (if hℓ : q₁ + j.val < q₁ then if hc : c₁.val < k₁ then S₁.w ⟨q₁ + j.val, hℓ⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.w ⟨q₁ + j.val - q₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if hℓ : q₁ + j.val < q₁ then if hc : c₂.val < k₁ then S₁.w ⟨q₁ + j.val, hℓ⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.w ⟨q₁ + j.val - q₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero q₂
        · intro j; simp only [hqRight j, hc₁, hc₂, ↓reduceDIte]; grind
      dsimp only
      rw [gPart1, gPart2, qPart1, qPart2]
      have hv1 := S₁.valid r s r₁ r₂ ⟨c₁.val, hc₁⟩ ⟨c₂.val, hc₂⟩
      have hceq : (⟨c₁.val, hc₁⟩ : Fin k₁) = ⟨c₂.val, hc₂⟩ ↔ c₁ = c₂ := by
        constructor
        · intro h; apply Fin.ext; have hv := congrArg Fin.val h; exact hv
        · intro h; subst h; rfl
      grind
    · dsimp only
      have hcne : c₁ ≠ c₂ := fun he => hc₂ (he ▸ hc₁)
      have z1 : finSum g₁ (fun i : Fin g₁ =>
          (if ht : i.val < g₁ then S₁.f ⟨i.val, ht⟩ r s else S₂.f ⟨i.val - g₁, by omega⟩ r s) *
          (if ht : i.val < g₁ then if hc : c₁.val < k₁ then S₁.u ⟨i.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.u ⟨i.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : i.val < g₁ then if hc : c₂.val < k₁ then S₁.v ⟨i.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.v ⟨i.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩) +
          (if ht : i.val < g₁ then S₁.fRev ⟨i.val, ht⟩ r s else S₂.fRev ⟨i.val - g₁, by omega⟩ r s) *
          (if ht : i.val < g₁ then if hc : c₁.val < k₁ then S₁.v ⟨i.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.v ⟨i.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : i.val < g₁ then if hc : c₂.val < k₁ then S₁.u ⟨i.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.u ⟨i.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero g₁
        intro i; simp only [i.isLt, hc₁, hc₂, ↓reduceDIte]; grind
      have z2 : finSum g₂ (fun j : Fin g₂ =>
          (if ht : g₁ + j.val < g₁ then S₁.f ⟨g₁ + j.val, ht⟩ r s else S₂.f ⟨g₁ + j.val - g₁, by omega⟩ r s) *
          (if ht : g₁ + j.val < g₁ then if hc : c₁.val < k₁ then S₁.u ⟨g₁ + j.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.u ⟨g₁ + j.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : g₁ + j.val < g₁ then if hc : c₂.val < k₁ then S₁.v ⟨g₁ + j.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.v ⟨g₁ + j.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩) +
          (if ht : g₁ + j.val < g₁ then S₁.fRev ⟨g₁ + j.val, ht⟩ r s else S₂.fRev ⟨g₁ + j.val - g₁, by omega⟩ r s) *
          (if ht : g₁ + j.val < g₁ then if hc : c₁.val < k₁ then S₁.v ⟨g₁ + j.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.v ⟨g₁ + j.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : g₁ + j.val < g₁ then if hc : c₂.val < k₁ then S₁.u ⟨g₁ + j.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.u ⟨g₁ + j.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero g₂
        intro j; simp only [hgRight j, hc₁, hc₂, ↓reduceDIte]; grind
      have z3 : finSum q₁ (fun i : Fin q₁ =>
          (if hℓ : i.val < q₁ then S₁.hSq ⟨i.val, hℓ⟩ r s else S₂.hSq ⟨i.val - q₁, by omega⟩ r s) *
          (if hℓ : i.val < q₁ then if hc : c₁.val < k₁ then S₁.w ⟨i.val, hℓ⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.w ⟨i.val - q₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if hℓ : i.val < q₁ then if hc : c₂.val < k₁ then S₁.w ⟨i.val, hℓ⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.w ⟨i.val - q₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero q₁
        intro i; simp only [i.isLt, hc₁, hc₂, ↓reduceDIte]; grind
      have z4 : finSum q₂ (fun j : Fin q₂ =>
          (if hℓ : q₁ + j.val < q₁ then S₁.hSq ⟨q₁ + j.val, hℓ⟩ r s else S₂.hSq ⟨q₁ + j.val - q₁, by omega⟩ r s) *
          (if hℓ : q₁ + j.val < q₁ then if hc : c₁.val < k₁ then S₁.w ⟨q₁ + j.val, hℓ⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.w ⟨q₁ + j.val - q₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if hℓ : q₁ + j.val < q₁ then if hc : c₂.val < k₁ then S₁.w ⟨q₁ + j.val, hℓ⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.w ⟨q₁ + j.val - q₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero q₂
        intro j; simp only [hqRight j, hc₁, hc₂, ↓reduceDIte]; grind
      rw [z1, z2, z3, z4]
      grind
    · dsimp only
      have hcne : c₁ ≠ c₂ := fun he => hc₁ (he ▸ hc₂)
      have z1 : finSum g₁ (fun i : Fin g₁ =>
          (if ht : i.val < g₁ then S₁.f ⟨i.val, ht⟩ r s else S₂.f ⟨i.val - g₁, by omega⟩ r s) *
          (if ht : i.val < g₁ then if hc : c₁.val < k₁ then S₁.u ⟨i.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.u ⟨i.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : i.val < g₁ then if hc : c₂.val < k₁ then S₁.v ⟨i.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.v ⟨i.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩) +
          (if ht : i.val < g₁ then S₁.fRev ⟨i.val, ht⟩ r s else S₂.fRev ⟨i.val - g₁, by omega⟩ r s) *
          (if ht : i.val < g₁ then if hc : c₁.val < k₁ then S₁.v ⟨i.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.v ⟨i.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : i.val < g₁ then if hc : c₂.val < k₁ then S₁.u ⟨i.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.u ⟨i.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero g₁
        intro i; simp only [i.isLt, hc₁, hc₂, ↓reduceDIte]; grind
      have z2 : finSum g₂ (fun j : Fin g₂ =>
          (if ht : g₁ + j.val < g₁ then S₁.f ⟨g₁ + j.val, ht⟩ r s else S₂.f ⟨g₁ + j.val - g₁, by omega⟩ r s) *
          (if ht : g₁ + j.val < g₁ then if hc : c₁.val < k₁ then S₁.u ⟨g₁ + j.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.u ⟨g₁ + j.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : g₁ + j.val < g₁ then if hc : c₂.val < k₁ then S₁.v ⟨g₁ + j.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.v ⟨g₁ + j.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩) +
          (if ht : g₁ + j.val < g₁ then S₁.fRev ⟨g₁ + j.val, ht⟩ r s else S₂.fRev ⟨g₁ + j.val - g₁, by omega⟩ r s) *
          (if ht : g₁ + j.val < g₁ then if hc : c₁.val < k₁ then S₁.v ⟨g₁ + j.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.v ⟨g₁ + j.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : g₁ + j.val < g₁ then if hc : c₂.val < k₁ then S₁.u ⟨g₁ + j.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.u ⟨g₁ + j.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero g₂
        intro j; simp only [hgRight j, hc₁, hc₂, ↓reduceDIte]; grind
      have z3 : finSum q₁ (fun i : Fin q₁ =>
          (if hℓ : i.val < q₁ then S₁.hSq ⟨i.val, hℓ⟩ r s else S₂.hSq ⟨i.val - q₁, by omega⟩ r s) *
          (if hℓ : i.val < q₁ then if hc : c₁.val < k₁ then S₁.w ⟨i.val, hℓ⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.w ⟨i.val - q₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if hℓ : i.val < q₁ then if hc : c₂.val < k₁ then S₁.w ⟨i.val, hℓ⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.w ⟨i.val - q₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero q₁
        intro i; simp only [i.isLt, hc₁, hc₂, ↓reduceDIte]; grind
      have z4 : finSum q₂ (fun j : Fin q₂ =>
          (if hℓ : q₁ + j.val < q₁ then S₁.hSq ⟨q₁ + j.val, hℓ⟩ r s else S₂.hSq ⟨q₁ + j.val - q₁, by omega⟩ r s) *
          (if hℓ : q₁ + j.val < q₁ then if hc : c₁.val < k₁ then S₁.w ⟨q₁ + j.val, hℓ⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.w ⟨q₁ + j.val - q₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if hℓ : q₁ + j.val < q₁ then if hc : c₂.val < k₁ then S₁.w ⟨q₁ + j.val, hℓ⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.w ⟨q₁ + j.val - q₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero q₂
        intro j; simp only [hqRight j, hc₁, hc₂, ↓reduceDIte]; grind
      rw [z1, z2, z3, z4]
      grind
    · dsimp only
      have gPart1 : finSum g₁ (fun i : Fin g₁ =>
          (if ht : i.val < g₁ then S₁.f ⟨i.val, ht⟩ r s else S₂.f ⟨i.val - g₁, by omega⟩ r s) *
          (if ht : i.val < g₁ then if hc : c₁.val < k₁ then S₁.u ⟨i.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.u ⟨i.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : i.val < g₁ then if hc : c₂.val < k₁ then S₁.v ⟨i.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.v ⟨i.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩) +
          (if ht : i.val < g₁ then S₁.fRev ⟨i.val, ht⟩ r s else S₂.fRev ⟨i.val - g₁, by omega⟩ r s) *
          (if ht : i.val < g₁ then if hc : c₁.val < k₁ then S₁.v ⟨i.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.v ⟨i.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : i.val < g₁ then if hc : c₂.val < k₁ then S₁.u ⟨i.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.u ⟨i.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero g₁
        intro i; simp only [i.isLt, hc₁, hc₂, ↓reduceDIte]; grind
      have gPart2 : finSum g₂ (fun j : Fin g₂ =>
          (if ht : g₁ + j.val < g₁ then S₁.f ⟨g₁ + j.val, ht⟩ r s else S₂.f ⟨g₁ + j.val - g₁, by omega⟩ r s) *
          (if ht : g₁ + j.val < g₁ then if hc : c₁.val < k₁ then S₁.u ⟨g₁ + j.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.u ⟨g₁ + j.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : g₁ + j.val < g₁ then if hc : c₂.val < k₁ then S₁.v ⟨g₁ + j.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.v ⟨g₁ + j.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩) +
          (if ht : g₁ + j.val < g₁ then S₁.fRev ⟨g₁ + j.val, ht⟩ r s else S₂.fRev ⟨g₁ + j.val - g₁, by omega⟩ r s) *
          (if ht : g₁ + j.val < g₁ then if hc : c₁.val < k₁ then S₁.v ⟨g₁ + j.val, ht⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.v ⟨g₁ + j.val - g₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if ht : g₁ + j.val < g₁ then if hc : c₂.val < k₁ then S₁.u ⟨g₁ + j.val, ht⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.u ⟨g₁ + j.val - g₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) =
          finSum g₂ (fun j =>
            S₂.f j r s * S₂.u j r₁ ⟨c₁.val - k₁, by omega⟩ * S₂.v j r₂ ⟨c₂.val - k₁, by omega⟩ +
            S₂.fRev j r s * S₂.v j r₁ ⟨c₁.val - k₁, by omega⟩ * S₂.u j r₂ ⟨c₂.val - k₁, by omega⟩) :=
        finSum_congr (fun j => by simp only [hgRight j, hc₁, hc₂, ↓reduceDIte, hgSub j])
      have qPart1 : finSum q₁ (fun i : Fin q₁ =>
          (if hℓ : i.val < q₁ then S₁.hSq ⟨i.val, hℓ⟩ r s else S₂.hSq ⟨i.val - q₁, by omega⟩ r s) *
          (if hℓ : i.val < q₁ then if hc : c₁.val < k₁ then S₁.w ⟨i.val, hℓ⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.w ⟨i.val - q₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if hℓ : i.val < q₁ then if hc : c₂.val < k₁ then S₁.w ⟨i.val, hℓ⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.w ⟨i.val - q₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero q₁
        intro i; simp only [i.isLt, hc₁, hc₂, ↓reduceDIte]; grind
      have qPart2 : finSum q₂ (fun j : Fin q₂ =>
          (if hℓ : q₁ + j.val < q₁ then S₁.hSq ⟨q₁ + j.val, hℓ⟩ r s else S₂.hSq ⟨q₁ + j.val - q₁, by omega⟩ r s) *
          (if hℓ : q₁ + j.val < q₁ then if hc : c₁.val < k₁ then S₁.w ⟨q₁ + j.val, hℓ⟩ r₁ ⟨c₁.val, hc⟩ else 0
           else if hc : c₁.val < k₁ then 0 else S₂.w ⟨q₁ + j.val - q₁, by omega⟩ r₁ ⟨c₁.val - k₁, by omega⟩) *
          (if hℓ : q₁ + j.val < q₁ then if hc : c₂.val < k₁ then S₁.w ⟨q₁ + j.val, hℓ⟩ r₂ ⟨c₂.val, hc⟩ else 0
           else if hc : c₂.val < k₁ then 0 else S₂.w ⟨q₁ + j.val - q₁, by omega⟩ r₂ ⟨c₂.val - k₁, by omega⟩)) =
          finSum q₂ (fun j => S₂.hSq j r s * S₂.w j r₁ ⟨c₁.val - k₁, by omega⟩ * S₂.w j r₂ ⟨c₂.val - k₁, by omega⟩) :=
        finSum_congr (fun j => by simp only [hqRight j, hc₁, hc₂, ↓reduceDIte, hqSub j])
      rw [gPart1, gPart2, qPart1, qPart2]
      have hv2 := S₂.valid r s r₁ r₂ ⟨c₁.val - k₁, by omega⟩ ⟨c₂.val - k₁, by omega⟩
      have hceq : (⟨c₁.val - k₁, by omega⟩ : Fin k₂) = ⟨c₂.val - k₁, by omega⟩ ↔ c₁ = c₂ := by
        constructor
        · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv; omega
        · intro h; subst h; rfl
      grind

theorem GramScheme.hcat_ternary {b k₁ k₂ g₁ g₂ q₁ q₂ : Nat}
    {S₁ : GramScheme Int b k₁ g₁ q₁} {S₂ : GramScheme Int b k₂ g₂ q₂}
    (hT₁ : IsTernaryScheme S₁) (hT₂ : IsTernaryScheme S₂) :
    IsTernaryScheme (S₁.hcat S₂) := by
  have h0 : isTernaryInt 0 := Or.inr (Or.inl rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t r c
    simp only [GramScheme.hcat]
    split <;> split <;> try exact ⟨h0, h0⟩
    · exact hT₁.1 _ r _
    · exact hT₂.1 _ r _
  · intro ℓ r c
    simp only [GramScheme.hcat]
    split <;> split <;> try exact h0
    · exact hT₁.2.1 _ r _
    · exact hT₂.2.1 _ r _
  · intro t r s
    simp only [GramScheme.hcat]
    split
    · exact hT₁.2.2.1 _ r s
    · exact hT₂.2.2.1 _ r s
  · intro ℓ r s
    simp only [GramScheme.hcat]
    split
    · exact hT₁.2.2.2 _ r s
    · exact hT₂.2.2.2 _ r s

theorem div_lt_of_lt_mul_left {N k x : Nat} (_hN : 0 < N) (hx : x < N * k) : x / N < k := by
  apply Classical.byContradiction
  intro hnot
  have hge : k ≤ x / N := by omega
  have hmul : N * k ≤ N * (x / N) := Nat.mul_le_mul_left N hge
  have hdiv : N * (x / N) + x % N = x := Nat.div_add_mod x N
  omega

theorem mul_add_div_left {N c r : Nat} (hr : r < N) : (N * c + r) / N = c := by
  have hN : 0 < N := by omega
  rw [Nat.add_comm, Nat.add_mul_div_left r c hN, Nat.div_eq_of_lt hr]
  omega

theorem mul_add_mod_left {N c r : Nat} (hr : r < N) : (N * c + r) % N = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

def blockIdx {N k : Nat} (c : Fin k) (r : Fin N) : Fin (N * k) :=
  ⟨N * c.val + r.val, by
    have hc : c.val + 1 ≤ k := c.isLt
    have hmul : N * (c.val + 1) ≤ N * k := Nat.mul_le_mul_left N hc
    have hsucc : N * (c.val + 1) = N * c.val + N := Nat.mul_succ N c.val
    omega⟩

theorem finSum_block_split {R : Type u} [CommRing R] (N k : Nat)
    (f : Fin (N * k) → R) :
    finSum (N * k) f =
      finSum k (fun c => finSum N (fun r => f (blockIdx c r))) := by
  induction k with
  | zero =>
    have hz : N * 0 = 0 := Nat.mul_zero N
    cases hz
    rfl
  | succ k ih =>
    have hsucc : N * (k + 1) = N * k + N := Nat.mul_succ N k
    let f' : Fin (N * k + N) → R := fun x => f ⟨x.val, by omega⟩
    have h0 : finSum (N * (k + 1)) f = finSum (N * k + N) f' := by
      cases hsucc
      exact finSum_congr (fun _ => rfl)
    rw [h0, finSum_split (N * k) N f', ih (fun x => f ⟨x.val, by omega⟩)]
    simp only [finSum]
    rfl

/-- Column-block diagonal evaluation of a bilinear tensor form on `B * k` basis tensors. -/
theorem bilinear_block_diag_eval {F : Type u} [CommRing F]
    {M N B k : Nat} (hN : 0 < N) (hB : 0 < B)
    (K : Fin M → Fin M → Fin N → Fin N → F)
    (Φ : Fin B → Fin M → Fin N → F)
    (d : Fin k → F) (w : Fin B → F)
    (hDiag : ∀ m₁ m₂ : Fin B,
      finSum M (fun r => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
        K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂)))) =
      if m₁ = m₂ then -(w m₁) else 0)
    (z : Fin (B * k) → F) :
    let E : Fin (B * k) → Fin M → Fin (N * k) → F := fun j r a =>
      if a.val / N = j.val / B then
        Φ ⟨j.val % B, Nat.mod_lt _ hB⟩ r ⟨a.val % N, Nat.mod_lt _ hN⟩
      else 0
    let Z : Fin M → Fin (N * k) → F := fun r a =>
      finSum (B * k) (fun j => E j r a * z j)
    finSum M (fun r => finSum M (fun s => finSum (N * k) (fun a => finSum (N * k) (fun b =>
      K r s ⟨a.val % N, Nat.mod_lt _ hN⟩ ⟨b.val % N, Nat.mod_lt _ hN⟩ *
      (if a.val / N = b.val / N then d ⟨a.val / N, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) *
      Z r a * Z s b)))) =
    -finSum (B * k) (fun j =>
      (d ⟨j.val / B, div_lt_of_lt_mul_left hB j.isLt⟩ *
       w ⟨j.val % B, Nat.mod_lt _ hB⟩) * (z j * z j)) := by
  intro E Z
  have hZcol : ∀ (r : Fin M) (c : Fin k) (r₁ : Fin N),
      Z r (blockIdx c r₁) = finSum B (fun m => Φ m r r₁ * z (blockIdx c m)) := by
    intro r c r₁
    simp only [Z]
    rw [finSum_block_split B k, finSum_eq_single c]
    · apply finSum_congr; intro m
      simp only [E, blockIdx]
      have hd1 : (N * c.val + r₁.val) / N = c.val := mul_add_div_left r₁.isLt
      have hm1 : (N * c.val + r₁.val) % N = r₁.val := mul_add_mod_left r₁.isLt
      have hd2 : (B * c.val + m.val) / B = c.val := mul_add_div_left m.isLt
      have hm2 : (B * c.val + m.val) % B = m.val := mul_add_mod_left m.isLt
      simp only [hd1, hd2, ↓reduceIte]
      have hrEq : (⟨(N * c.val + r₁.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = r₁ := Fin.ext hm1
      have hmEq : (⟨(B * c.val + m.val) % B, Nat.mod_lt _ hB⟩ : Fin B) = m := Fin.ext hm2
      rw [hrEq, hmEq]
    · intro c' hc'
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero B
      · intro m
        simp only [E, blockIdx]
        have hd1 : (N * c.val + r₁.val) / N = c.val := mul_add_div_left r₁.isLt
        have hd2 : (B * c'.val + m.val) / B = c'.val := mul_add_div_left m.isLt
        have hne : c.val ≠ c'.val := fun he => hc' (Fin.ext he).symm
        simp only [hd1, hd2, hne, ↓reduceIte]
        grind
  have hLHS :
      finSum M (fun r => finSum M (fun s => finSum (N * k) (fun a => finSum (N * k) (fun b =>
        K r s ⟨a.val % N, Nat.mod_lt _ hN⟩ ⟨b.val % N, Nat.mod_lt _ hN⟩ *
        (if a.val / N = b.val / N then d ⟨a.val / N, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) *
        Z r a * Z s b)))) =
      finSum k (fun c => d c *
        finSum M (fun r => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
          K r s r₁ r₂ *
          (finSum B (fun m => Φ m r r₁ * z (blockIdx c m))) *
          (finSum B (fun m => Φ m s r₂ * z (blockIdx c m)))))))) := by
    have stepA :
        finSum M (fun r => finSum M (fun s => finSum (N * k) (fun a => finSum (N * k) (fun b =>
          K r s ⟨a.val % N, Nat.mod_lt _ hN⟩ ⟨b.val % N, Nat.mod_lt _ hN⟩ *
          (if a.val / N = b.val / N then d ⟨a.val / N, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) *
          Z r a * Z s b)))) =
        finSum M (fun r => finSum M (fun s => finSum k (fun c =>
          finSum N (fun r₁ => finSum N (fun r₂ =>
            d c * (K r s r₁ r₂ *
              (finSum B (fun m => Φ m r r₁ * z (blockIdx c m))) *
              (finSum B (fun m => Φ m s r₂ * z (blockIdx c m))))))))) := by
      apply finSum_congr; intro r
      apply finSum_congr; intro s
      rw [finSum_block_split N k]
      apply finSum_congr; intro c₁
      have stepB : ∀ r₁ : Fin N,
          finSum (N * k) (fun b =>
            K r s ⟨(blockIdx c₁ r₁).val % N, Nat.mod_lt _ hN⟩ ⟨b.val % N, Nat.mod_lt _ hN⟩ *
            (if (blockIdx c₁ r₁).val / N = b.val / N then
              d ⟨(blockIdx c₁ r₁).val / N, div_lt_of_lt_mul_left hN (blockIdx c₁ r₁).isLt⟩
            else 0) *
            Z r (blockIdx c₁ r₁) * Z s b) =
          finSum N (fun r₂ =>
            d c₁ * (K r s r₁ r₂ *
              (finSum B (fun m => Φ m r r₁ * z (blockIdx c₁ m))) *
              (finSum B (fun m => Φ m s r₂ * z (blockIdx c₁ m))))) := by
        intro r₁
        rw [finSum_block_split N k, finSum_eq_single c₁]
        · apply finSum_congr; intro r₂
          rw [hZcol r c₁ r₁, hZcol s c₁ r₂]
          have hd1 : (blockIdx c₁ r₁).val / N = c₁.val := mul_add_div_left r₁.isLt
          have hd2 : (blockIdx c₁ r₂).val / N = c₁.val := mul_add_div_left r₂.isLt
          have hm1 : (blockIdx c₁ r₁).val % N = r₁.val := mul_add_mod_left r₁.isLt
          have hm2 : (blockIdx c₁ r₂).val % N = r₂.val := mul_add_mod_left r₂.isLt
          have hr1Eq : (⟨(blockIdx c₁ r₁).val % N, Nat.mod_lt _ hN⟩ : Fin N) = r₁ := Fin.ext hm1
          have hr2Eq : (⟨(blockIdx c₁ r₂).val % N, Nat.mod_lt _ hN⟩ : Fin N) = r₂ := Fin.ext hm2
          have hcEq : (⟨(blockIdx c₁ r₁).val / N, div_lt_of_lt_mul_left hN (blockIdx c₁ r₁).isLt⟩ : Fin k) = c₁ :=
            Fin.ext hd1
          have hcond : (blockIdx c₁ r₁).val / N = (blockIdx c₁ r₂).val / N := by omega
          rw [hr1Eq, hr2Eq, hcEq]
          grind
        · intro c₂ hc₂
          rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero N
          intro r₂
          have hd1 : (blockIdx c₁ r₁).val / N = c₁.val := mul_add_div_left r₁.isLt
          have hd2 : (blockIdx c₂ r₂).val / N = c₂.val := mul_add_div_left r₂.isLt
          have hne : c₁.val ≠ c₂.val := fun he => hc₂ (Fin.ext he).symm
          grind
      exact finSum_congr stepB
    rw [stepA]
    have comm1 : ∀ r : Fin M,
        finSum M (fun s => finSum k (fun c => finSum N (fun r₁ => finSum N (fun r₂ =>
          d c * (K r s r₁ r₂ *
            (finSum B (fun m => Φ m r r₁ * z (blockIdx c m))) *
            (finSum B (fun m => Φ m s r₂ * z (blockIdx c m)))))))) =
        finSum k (fun c => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
          d c * (K r s r₁ r₂ *
            (finSum B (fun m => Φ m r r₁ * z (blockIdx c m))) *
            (finSum B (fun m => Φ m s r₂ * z (blockIdx c m)))))))) :=
      fun r => finSum_comm M k _
    rw [finSum_congr comm1, finSum_comm M k]
    apply finSum_congr; intro c
    rw [← finSum_mul_left]
    apply finSum_congr; intro r
    rw [← finSum_mul_left]
    apply finSum_congr; intro s
    rw [← finSum_mul_left]
    apply finSum_congr; intro r₁
    rw [← finSum_mul_left]
  rw [hLHS]
  have hInnerCol : ∀ c : Fin k,
      finSum M (fun r => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
        K r s r₁ r₂ *
        (finSum B (fun m => Φ m r r₁ * z (blockIdx c m))) *
        (finSum B (fun m => Φ m s r₂ * z (blockIdx c m))))))) =
      -finSum B (fun m => w m * (z (blockIdx c m) * z (blockIdx c m))) := by
    intro c
    let zc : Fin B → F := fun m => z (blockIdx c m)
    change finSum M (fun r => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
        K r s r₁ r₂ * (finSum B (fun m₁ => Φ m₁ r r₁ * zc m₁)) *
        (finSum B (fun m₂ => Φ m₂ s r₂ * zc m₂)))))) =
      -finSum B (fun m => w m * (zc m * zc m))
    have expandB :
        finSum M (fun r => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
          K r s r₁ r₂ * (finSum B (fun m₁ => Φ m₁ r r₁ * zc m₁)) *
          (finSum B (fun m₂ => Φ m₂ s r₂ * zc m₂)))))) =
        finSum B (fun m₁ => finSum B (fun m₂ =>
          (finSum M (fun r => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
            K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂))))) * (zc m₁ * zc m₂))) := by
      have s1 : ∀ r s r₁ r₂,
          K r s r₁ r₂ * (finSum B (fun m₁ => Φ m₁ r r₁ * zc m₁)) *
          (finSum B (fun m₂ => Φ m₂ s r₂ * zc m₂)) =
          finSum B (fun m₁ => finSum B (fun m₂ =>
            (K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂) * (zc m₁ * zc m₂))) := by
        intro r s r₁ r₂
        rw [← finSum_mul_left B (K r s r₁ r₂), ← finSum_mul_right]
        apply finSum_congr; intro m₁
        rw [← finSum_mul_left]
        exact finSum_congr (fun m₂ => by grind)
      have s2 :
          finSum M (fun r => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
            K r s r₁ r₂ * (finSum B (fun m₁ => Φ m₁ r r₁ * zc m₁)) *
            (finSum B (fun m₂ => Φ m₂ s r₂ * zc m₂)))))) =
          finSum M (fun r => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
            finSum B (fun m₁ => finSum B (fun m₂ =>
              (K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂) * (zc m₁ * zc m₂))))))) :=
        finSum_congr (fun r => finSum_congr (fun s => finSum_congr (fun r₁ => finSum_congr (fun r₂ => s1 r s r₁ r₂))))
      rw [s2]
      have pull1 : ∀ r s r₁,
          finSum N (fun r₂ => finSum B (fun m₁ => finSum B (fun m₂ =>
            (K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂) * (zc m₁ * zc m₂)))) =
          finSum B (fun m₁ => finSum B (fun m₂ => finSum N (fun r₂ =>
            (K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂) * (zc m₁ * zc m₂)))) := by
        intro r s r₁
        rw [finSum_comm N B]
        exact finSum_congr (fun m₁ => finSum_comm N B _)
      rw [finSum_congr (fun r => finSum_congr (fun s => finSum_congr (fun r₁ => pull1 r s r₁)))]
      have pull2 : ∀ r s,
          finSum N (fun r₁ => finSum B (fun m₁ => finSum B (fun m₂ => finSum N (fun r₂ =>
            (K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂) * (zc m₁ * zc m₂))))) =
          finSum B (fun m₁ => finSum B (fun m₂ => finSum N (fun r₁ => finSum N (fun r₂ =>
            (K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂) * (zc m₁ * zc m₂))))) := by
        intro r s
        rw [finSum_comm N B]
        exact finSum_congr (fun m₁ => finSum_comm N B _)
      rw [finSum_congr (fun r => finSum_congr (fun s => pull2 r s))]
      have pull3 : ∀ r,
          finSum M (fun s => finSum B (fun m₁ => finSum B (fun m₂ => finSum N (fun r₁ => finSum N (fun r₂ =>
            (K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂) * (zc m₁ * zc m₂)))))) =
          finSum B (fun m₁ => finSum B (fun m₂ => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
            (K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂) * (zc m₁ * zc m₂)))))) := by
        intro r
        rw [finSum_comm M B]
        exact finSum_congr (fun m₁ => finSum_comm M B _)
      rw [finSum_congr pull3, finSum_comm M B]
      apply finSum_congr; intro m₁
      rw [finSum_comm M B]
      apply finSum_congr; intro m₂
      rw [← finSum_mul_right]
      apply finSum_congr; intro r
      rw [← finSum_mul_right]
      apply finSum_congr; intro s
      rw [← finSum_mul_right]
      apply finSum_congr; intro r₁
      rw [← finSum_mul_right]
    rw [expandB]
    have hdiagCollapse : ∀ m₁ : Fin B,
        finSum B (fun m₂ =>
          (finSum M (fun r => finSum M (fun s => finSum N (fun r₁ => finSum N (fun r₂ =>
            K r s r₁ r₂ * Φ m₁ r r₁ * Φ m₂ s r₂))))) * (zc m₁ * zc m₂)) =
        -(w m₁ * (zc m₁ * zc m₁)) := by
      intro m₁
      rw [finSum_eq_single m₁]
      · rw [hDiag m₁ m₁]
        simp only [↓reduceIte]
        grind
      · intro m₂ hm₂
        rw [hDiag m₁ m₂]
        simp only [hm₂.symm, ↓reduceIte]
        grind
    rw [finSum_congr hdiagCollapse, finSum_neg]
  rw [finSum_congr (fun c => by rw [hInnerCol c])]
  rw [finSum_block_split B k, ← finSum_neg]
  apply finSum_congr; intro c
  rw [← finSum_neg, ← finSum_mul_left, ← finSum_neg]
  apply finSum_congr; intro m
  have hd : (blockIdx c m).val / B = c.val := mul_add_div_left m.isLt
  have hm : (blockIdx c m).val % B = m.val := mul_add_mod_left m.isLt
  have hcEq : (⟨(blockIdx c m).val / B, div_lt_of_lt_mul_left hB (blockIdx c m).isLt⟩ : Fin k) = c := Fin.ext hd
  have hmEq : (⟨(blockIdx c m).val % B, Nat.mod_lt _ hB⟩ : Fin B) = m := Fin.ext hm
  rw [hcEq, hmEq]
  grind

end CombinatorsAndBlockDiag

end GramObstructions
