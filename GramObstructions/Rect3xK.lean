-- SPDX-License-Identifier: Apache-2.0
import Init
import GramObstructions.LinearAlgebra
import GramObstructions.Scheme

/-!
# Exact General-Product Complexity of Rectangular `3 × k` Block Gram (`g(3, k) = ⌈5k/2⌉`)

Formalizes both halves of `g(3, k) = ⌈5k/2⌉ = (5 * k + 1) / 2` in pure `Init`:
1. **Constructive Upper Bound (for all `k : Nat`)**: Explicit strict-ternary `3 × 1` `(3, 3)`,
   `3 × 2` `(5, 8)`, and `3 × 3` `(8, 11)` schemes, concatenated inductively to produce a
   strict-ternary `3 × k` scheme with `5 * (k / 2) + 3 * (k % 2) = (5 * k + 1) / 2` general
   products and `8 * (k / 2) + 3 * (k % 2)` recursive squares over every commutative ring `R`,
   computing `exactBlockGram` on non-commuting `d × d` blocks of arbitrary size `d`.
2. **Exact Lower Bound (over every ordered field `F`, including `Rat`)**: Every `3 × k` block Gram
   scheme over `F` (with any unrestricted finite budget `q` of recursive squares) satisfies
   `5 * k ≤ 2 * g`, hence `(5 * k + 1) / 2 ≤ g`.
3. **Algebraic Strassen-Recursion Caveat**: Exact ordered-field proof that trading general products
   for additional recursive squares in `(8, 11)` (`3 × 3`) and `(44, 35)` (`5 × 5`) yields a strictly
   larger recursive complexity ratio `g / (B - q)` than naive block recursion whenever `11 < B < 27`
   (resp. `35 < B` and `3 * B < 325`), covering Strassen's `ω = log₂ 7`.
-/

namespace GramObstructions

open Std Lean.Grind

section ExplicitBaseSchemes

private def atVec (xs : List Int) (idx : Nat) : Int := xs[idx]?.getD 0

private def u3x1 (t : Fin 3) (r : Fin 3) (_ : Fin 1) : Int :=
  match t.val, r.val with
  | 0, 0 | 1, 0 | 2, 1 => 1
  | _, _ => 0

private def v3x1 (t : Fin 3) (r : Fin 3) (_ : Fin 1) : Int :=
  match t.val, r.val with
  | 0, 1 | 1, 2 | 2, 2 => 1
  | _, _ => 0

private def w3x1 (ℓ : Fin 3) (r : Fin 3) (_ : Fin 1) : Int :=
  if ℓ.val = r.val then 1 else 0

private def f3x1 (t : Fin 3) (r s : Fin 3) : Int :=
  match t.val, r.val, s.val with
  | 0, 0, 1 | 1, 0, 2 | 2, 1, 2 => 1
  | _, _, _ => 0

private def fRev3x1 (t : Fin 3) (r s : Fin 3) : Int :=
  match t.val, r.val, s.val with
  | 0, 1, 0 | 1, 2, 0 | 2, 2, 1 => 1
  | _, _, _ => 0

private def hSq3x1 (ℓ : Fin 3) (r s : Fin 3) : Int :=
  if ℓ.val = r.val ∧ r.val = s.val then 1 else 0

private theorem valid3x1_bool :
    checkIntGramValid 3 1 3 3 1 u3x1 v3x1 w3x1 f3x1 fRev3x1 hSq3x1 = true := by
  decide +kernel

/-- Strict-ternary `3 × 1` Gram scheme with `3` general products and `3` recursive squares. -/
def scheme3x1 : GramScheme Int 3 1 3 3 where
  u := u3x1
  v := v3x1
  w := w3x1
  f := f3x1
  fRev := fRev3x1
  hSq := hSq3x1
  valid := checkIntGramValid_sound valid3x1_bool

theorem scheme3x1_ternary : IsTernaryScheme scheme3x1 :=
  checkTernaryScheme_sound (by decide +kernel)

private def u3x2Table : List (List Int) :=
  [[1, 0, 0, -1, 1, 1],
   [1, 0, 0, 0, 1, 0],
   [0, 0, 1, 0, 0, -1],
   [-1, 0, 0, 0, -1, -1],
   [0, 0, -1, 0, 0, 0]]

private def v3x2Table : List (List Int) :=
  [[0, 1, 1, 0, 0, 0],
   [0, 1, 0, 0, 1, 0],
   [0, 0, 0, 1, 0, -1],
   [0, 1, 0, 0, 0, 0],
   [0, 0, 0, 1, -1, -1]]

private def f3x2Table : List (List Int) :=
  [[0, 0, 0, -1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, -1, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, -1, 0, 0, -1, 0, 0],
   [0, 1, 0, 0, 0, 1, 0, 0, 1]]

private def fRev3x2Table : List (List Int) :=
  [[0, -1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, -1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 1],
   [0, -1, -1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 1, 1]]

private def w3x2Table : List (List Int) :=
  [[0, 0, 0, 1, 0, -1],
   [0, 0, 0, 1, 0, 0],
   [0, 0, 1, 0, -1, 0],
   [0, 0, 1, 0, 0, 0],
   [0, 1, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 1, 0],
   [1, 0, 1, 0, 0, 0]]

private def hSq3x2Table : List (List Int) :=
  [[0, 0, 0, 0, 0, -1, 0, -1, -1],
   [0, 0, 0, 0, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, -1, 0, -1, 1, 0, 0, 0, -1],
   [1, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, -1, -1, -1, 0, 0, -1, 0, 0],
   [0, 0, 1, 0, 0, 0, 1, 0, 0],
   [0, 1, 0, 1, 0, 0, 0, 0, 0]]

private def u3x2 (t : Fin 5) (r : Fin 3) (c : Fin 2) : Int :=
  atVec (u3x2Table[t.val]?.getD []) (2 * r.val + c.val)

private def v3x2 (t : Fin 5) (r : Fin 3) (c : Fin 2) : Int :=
  atVec (v3x2Table[t.val]?.getD []) (2 * r.val + c.val)

private def w3x2 (ℓ : Fin 8) (r : Fin 3) (c : Fin 2) : Int :=
  atVec (w3x2Table[ℓ.val]?.getD []) (2 * r.val + c.val)

private def f3x2 (t : Fin 5) (r s : Fin 3) : Int :=
  atVec (f3x2Table[t.val]?.getD []) (3 * r.val + s.val)

private def fRev3x2 (t : Fin 5) (r s : Fin 3) : Int :=
  atVec (fRev3x2Table[t.val]?.getD []) (3 * r.val + s.val)

private def hSq3x2 (ℓ : Fin 8) (r s : Fin 3) : Int :=
  atVec (hSq3x2Table[ℓ.val]?.getD []) (3 * r.val + s.val)

private theorem valid3x2_bool :
    checkIntGramValid 3 2 5 8 1 u3x2 v3x2 w3x2 f3x2 fRev3x2 hSq3x2 = true := by
  decide +kernel

/-- Strict-ternary `3 × 2` Gram scheme with `5` general products and `8` recursive squares. -/
def scheme3x2 : GramScheme Int 3 2 5 8 where
  u := u3x2
  v := v3x2
  w := w3x2
  f := f3x2
  fRev := fRev3x2
  hSq := hSq3x2
  valid := checkIntGramValid_sound valid3x2_bool

theorem scheme3x2_ternary : IsTernaryScheme scheme3x2 :=
  checkTernaryScheme_sound (by decide +kernel)

/-- Strict-ternary `3 × 3` Gram scheme with `8` general products and `11` recursive squares. -/
def scheme3x3 : GramScheme Int 3 3 8 11 :=
  (scheme3x2.hcat scheme3x1).castCounts rfl rfl rfl

theorem scheme3x3_ternary : IsTernaryScheme scheme3x3 :=
  GramScheme.castCounts_ternary (GramScheme.hcat_ternary scheme3x2_ternary scheme3x1_ternary) rfl rfl rfl

/-- Inductive tiling construction of a strict-ternary `3 × k` Gram scheme for every `k : Nat`,
achieving `5 * (k / 2) + 3 * (k % 2)` general products and `8 * (k / 2) + 3 * (k % 2)` squares. -/
def scheme3xK : (k : Nat) → GramScheme Int 3 k (5 * (k / 2) + 3 * (k % 2)) (8 * (k / 2) + 3 * (k % 2))
  | 0 => GramScheme.empty 3
  | 1 => scheme3x1
  | k + 2 => (scheme3xK k |>.hcat scheme3x2).castCounts rfl (by omega) (by omega)

theorem scheme3xK_ternary : ∀ k : Nat, IsTernaryScheme (scheme3xK k)
  | 0 => GramScheme.empty_ternary 3
  | 1 => scheme3x1_ternary
  | k + 2 =>
      GramScheme.castCounts_ternary
        (GramScheme.hcat_ternary (scheme3xK_ternary k) scheme3x2_ternary)
        rfl (by omega) (by omega)

/-- Exact arithmetic identity `5 * (k / 2) + 3 * (k % 2) = (5 * k + 1) / 2 = ⌈5k / 2⌉` for all `k`. -/
theorem gram3xK_ceil_eq (k : Nat) : 5 * (k / 2) + 3 * (k % 2) = (5 * k + 1) / 2 := by
  omega

/-- Universal `3 × k` Gram scheme over any commutative ring `R` with `(5 * k + 1) / 2` general
products and `8 * (k / 2) + 3 * (k % 2)` recursive squares. -/
def scheme3xKOverRing (R : Type u) [CommRing R] (k : Nat) :
    GramScheme R 3 k ((5 * k + 1) / 2) (8 * (k / 2) + 3 * (k % 2)) :=
  ((scheme3xK k).ofInt (R := R)).castCounts rfl (gram3xK_ceil_eq k) rfl

/-- Exact evaluation soundness of `scheme3xKOverRing` on non-commuting `d × d` blocks for all `k, d`. -/
theorem scheme3xK_computes_block_gram {R : Type u} [CommRing R] (k d : Nat)
    (X : Fin 3 → Fin k → BlockMat R d) (r s : Fin 3) (i j : Fin d) :
    evalSchemeOutput (scheme3xKOverRing R k) X r s i j = exactBlockGram X r s i j :=
  scheme_computes_block_gram (scheme3xKOverRing R k) X r s i j

end ExplicitBaseSchemes

section LowerBound3xK

/-- Five pairwise-orthogonal `3 × 3` integer symmetric traceless basis matrices. -/
def symTraceless3Int (m : Fin 5) (r s : Fin 3) : Int :=
  match m.val, r.val, s.val with
  | 0, 0, 1 | 0, 1, 0 => 1
  | 1, 0, 2 | 1, 2, 0 => 1
  | 2, 1, 2 | 2, 2, 1 => 1
  | 3, 0, 0 => 1
  | 3, 1, 1 => -1
  | 4, 0, 0 | 4, 1, 1 => 1
  | 4, 2, 2 => -2
  | _, _, _ => 0

/-- Positive norm-squared weights `(2, 2, 2, 2, 6)` of `symTraceless3Int` under the skew operator. -/
def sym3WeightInt (m : Fin 5) : Int :=
  if m.val = 4 then 6 else 2

private def checkSym3DiagBool : Bool :=
  finAll 5 fun m₁ => finAll 5 fun m₂ =>
    (finSum 3 fun r => finSum 3 fun s => finSum 3 fun r₁ => finSum 3 fun r₂ =>
      skewBasis (R := Int) r s r₁ r₂ * symTraceless3Int m₁ r r₁ * symTraceless3Int m₂ s r₂) ==
    (if m₁ = m₂ then -(sym3WeightInt m₁) else 0)

private theorem checkSym3Diag_true : checkSym3DiagBool = true := by
  decide +kernel

attribute [local instance] Ring.intCast in
private theorem finSum_intCast_local {F : Type u} [CommRing F] {n : Nat} (f : Fin n → Int) :
    ((finSum n f : Int) : F) = finSum n (fun i => ((f i : Int) : F)) := by
  induction n with
  | zero => simp only [finSum]; exact Ring.intCast_zero
  | succ n ih => simp only [finSum]; rw [Ring.intCast_add, ih]

attribute [local instance] Ring.intCast in
private theorem skewBasis_intCast {F : Type u} [CommRing F] {b : Nat} (r s r₁ r₂ : Fin b) :
    ((skewBasis (R := Int) r s r₁ r₂ : Int) : F) = skewBasis (R := F) r s r₁ r₂ := by
  unfold skewBasis
  rw [Ring.intCast_sub]
  by_cases h1 : r₁ = r ∧ r₂ = s <;> by_cases h2 : r₁ = s ∧ r₂ = r
  · have h1Z : (if r₁ = r ∧ r₂ = s then (1 : Int) else 0) = 1 := by grind
    have h1F : (if r₁ = r ∧ r₂ = s then (1 : F) else 0) = 1 := by grind
    have h2Z : (if r₁ = s ∧ r₂ = r then (1 : Int) else 0) = 1 := by grind
    have h2F : (if r₁ = s ∧ r₂ = r then (1 : F) else 0) = 1 := by grind
    rw [h1Z, h1F, h2Z, h2F, Ring.intCast_one]
  · have h1Z : (if r₁ = r ∧ r₂ = s then (1 : Int) else 0) = 1 := by grind
    have h1F : (if r₁ = r ∧ r₂ = s then (1 : F) else 0) = 1 := by grind
    have h2Z : (if r₁ = s ∧ r₂ = r then (1 : Int) else 0) = 0 := by grind
    have h2F : (if r₁ = s ∧ r₂ = r then (1 : F) else 0) = 0 := by grind
    rw [h1Z, h1F, h2Z, h2F, Ring.intCast_one, Ring.intCast_zero]
  · have h1Z : (if r₁ = r ∧ r₂ = s then (1 : Int) else 0) = 0 := by grind
    have h1F : (if r₁ = r ∧ r₂ = s then (1 : F) else 0) = 0 := by grind
    have h2Z : (if r₁ = s ∧ r₂ = r then (1 : Int) else 0) = 1 := by grind
    have h2F : (if r₁ = s ∧ r₂ = r then (1 : F) else 0) = 1 := by grind
    rw [h1Z, h1F, h2Z, h2F, Ring.intCast_zero, Ring.intCast_one]
  · have h1Z : (if r₁ = r ∧ r₂ = s then (1 : Int) else 0) = 0 := by grind
    have h1F : (if r₁ = r ∧ r₂ = s then (1 : F) else 0) = 0 := by grind
    have h2Z : (if r₁ = s ∧ r₂ = r then (1 : Int) else 0) = 0 := by grind
    have h2F : (if r₁ = s ∧ r₂ = r then (1 : F) else 0) = 0 := by grind
    rw [h1Z, h1F, h2Z, h2F, Ring.intCast_zero]

attribute [local instance] Ring.intCast in
private theorem sym3_diag_over_ring {F : Type u} [CommRing F] (m₁ m₂ : Fin 5) :
    finSum 3 (fun r => finSum 3 (fun s => finSum 3 (fun r₁ => finSum 3 (fun r₂ =>
      skewBasis (R := F) r s r₁ r₂ *
      (symTraceless3Int m₁ r r₁ : F) *
      (symTraceless3Int m₂ s r₂ : F))))) =
    if m₁ = m₂ then -((sym3WeightInt m₁ : Int) : F) else 0 := by
  have hBool := finAll_eq_true (finAll_eq_true checkSym3Diag_true m₁) m₂
  have hInt := beq_iff_eq.mp hBool
  have hCast := congrArg (fun z : Int => (z : F)) hInt
  rw [finSum_intCast_local] at hCast
  have hExpand :
      finSum 3 (fun r =>
        ((finSum 3 fun s => finSum 3 fun r₁ => finSum 3 fun r₂ =>
          skewBasis (R := Int) r s r₁ r₂ * symTraceless3Int m₁ r r₁ * symTraceless3Int m₂ s r₂ : Int) : F)) =
      finSum 3 (fun r => finSum 3 (fun s => finSum 3 (fun r₁ => finSum 3 (fun r₂ =>
        skewBasis (R := F) r s r₁ r₂ *
        (symTraceless3Int m₁ r r₁ : F) *
        (symTraceless3Int m₂ s r₂ : F))))) := by
    apply finSum_congr; intro r
    rw [finSum_intCast_local]; apply finSum_congr; intro s
    rw [finSum_intCast_local]; apply finSum_congr; intro r₁
    rw [finSum_intCast_local]; apply finSum_congr; intro r₂
    rw [Ring.intCast_mul, Ring.intCast_mul, skewBasis_intCast]
  rw [hExpand] at hCast
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [↓reduceIte, Ring.intCast_neg] at hCast ⊢
    exact hCast
  · simp only [hm, ↓reduceIte, Ring.intCast_zero] at hCast ⊢
    exact hCast

attribute [local instance] Ring.intCast in
private theorem sym3Weight_pos
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    (m : Fin 5) : (0 : F) < (sym3WeightInt m : F) := by
  unfold sym3WeightInt
  have h1 : (0 : F) < 1 := OrderedRing.zero_lt_one
  by_cases hm : m.val = 4
  · simp only [hm, ↓reduceIte]
    have h6 : ((6 : Int) : F) = 1 + 1 + 1 + 1 + 1 + 1 := by grind
    rw [h6]; grind
  · simp only [hm, ↓reduceIte]
    have h2 : ((2 : Int) : F) = 1 + 1 := by grind
    rw [h2]; grind

attribute [local instance] Ring.intCast in
/-- Exact skew-inertia lower bound for `3 × k` weighted skew decompositions over any ordered field `F`:
if all column weights `W.d c` are strictly positive, then `5 * k ≤ 2 * g`. -/
theorem skewDecomp3xK_lower_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {k g : Nat} (W : WeightedSkewDecomp F 3 k g) (hd : ∀ c : Fin k, 0 < W.d c) :
    5 * k ≤ 2 * g := by
  have hN : 0 < 3 := by decide
  have hB : 0 < 5 := by decide
  let Φ : Fin 5 → Fin 3 → Fin 3 → F := fun m r r₁ => (symTraceless3Int m r r₁ : F)
  let w : Fin 5 → F := fun m => (sym3WeightInt m : F)
  let E : Fin (5 * k) → Fin 3 → Fin (3 * k) → F := fun j r a =>
    if a.val / 3 = j.val / 5 then
      Φ ⟨j.val % 5, Nat.mod_lt _ hB⟩ r ⟨a.val % 3, Nat.mod_lt _ hN⟩
    else 0
  let Z : (Fin (5 * k) → F) → Fin 3 → Fin (3 * k) → F := fun z r a =>
    finSum (5 * k) (fun j => E j r a * z j)
  let uFlat : Fin g → Fin (3 * k) → F := fun t a =>
    W.u t ⟨a.val % 3, Nat.mod_lt _ hN⟩ ⟨a.val / 3, div_lt_of_lt_mul_left hN a.isLt⟩
  let vFlat : Fin g → Fin (3 * k) → F := fun t a =>
    W.v t ⟨a.val % 3, Nat.mod_lt _ hN⟩ ⟨a.val / 3, div_lt_of_lt_mul_left hN a.isLt⟩
  have hwedge : ∀ t : Fin g, ∃ p q : Fin 3 → F,
      ∀ i j : Fin 3, W.C t i j = p i * q j - q i * p j :=
    fun t => skew3_to_wedge (W.C t) (W.skew_diag t) (W.skew_symm t)
  let pOf : Fin g → Fin 3 → F := fun t => Classical.choose (hwedge t)
  let qOf : Fin g → Fin 3 → F := fun t => Classical.choose (Classical.choose_spec (hwedge t))
  have hpq : ∀ (t : Fin g) (i j : Fin 3), W.C t i j = pOf t i * qOf t j - qOf t i * pOf t j :=
    fun t => Classical.choose_spec (Classical.choose_spec (hwedge t))
  let Q : (Fin (5 * k) → F) → F := fun z =>
    finSum 3 (fun r => finSum 3 (fun s => finSum (3 * k) (fun a => finSum (3 * k) (fun b =>
      skewBasis r s ⟨a.val % 3, Nat.mod_lt _ hN⟩ ⟨b.val % 3, Nat.mod_lt _ hN⟩ *
      (if a.val / 3 = b.val / 3 then W.d ⟨a.val / 3, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) *
      Z z r a * Z z s b))))
  let qTerm : Fin g → (Fin (5 * k) → F) → F := fun t z =>
    finSum 3 (fun r => finSum 3 (fun s => finSum (3 * k) (fun a => finSum (3 * k) (fun b =>
      (pOf t r * qOf t s - qOf t r * pOf t s) *
      (uFlat t a * vFlat t b - vFlat t a * uFlat t b) *
      Z z r a * Z z s b))))
  let ℓ₁ : Fin g → Fin (5 * k) → F := fun t j =>
    pairTensor (pOf t) (uFlat t) (E j) - pairTensor (qOf t) (vFlat t) (E j)
  let ℓ₂ : Fin g → Fin (5 * k) → F := fun t j =>
    pairTensor (pOf t) (vFlat t) (E j) + pairTensor (qOf t) (uFlat t) (E j)
  apply sum_of_rank2_nonneg_bound Q qTerm ℓ₁ ℓ₂
  · intro z
    simp only [Q, qTerm]
    have hSwap :
        finSum 3 (fun r => finSum 3 (fun s => finSum (3 * k) (fun a => finSum (3 * k) (fun b =>
          skewBasis r s ⟨a.val % 3, Nat.mod_lt _ hN⟩ ⟨b.val % 3, Nat.mod_lt _ hN⟩ *
          (if a.val / 3 = b.val / 3 then W.d ⟨a.val / 3, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) *
          Z z r a * Z z s b)))) =
        finSum 3 (fun r => finSum 3 (fun s => finSum (3 * k) (fun a => finSum (3 * k) (fun b =>
          finSum g (fun t =>
            (pOf t r * qOf t s - qOf t r * pOf t s) *
            (uFlat t a * vFlat t b - vFlat t a * uFlat t b) *
            Z z r a * Z z s b))))) := by
      apply finSum_congr; intro r
      apply finSum_congr; intro s
      apply finSum_congr; intro a
      apply finSum_congr; intro b
      have hdec := W.decomp r s ⟨a.val % 3, Nat.mod_lt _ hN⟩ ⟨b.val % 3, Nat.mod_lt _ hN⟩
        ⟨a.val / 3, div_lt_of_lt_mul_left hN a.isLt⟩ ⟨b.val / 3, div_lt_of_lt_mul_left hN b.isLt⟩
      have hceq : (if (⟨a.val / 3, div_lt_of_lt_mul_left hN a.isLt⟩ : Fin k) =
          ⟨b.val / 3, div_lt_of_lt_mul_left hN b.isLt⟩ then W.d ⟨a.val / 3, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) =
          (if a.val / 3 = b.val / 3 then W.d ⟨a.val / 3, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) := by
        by_cases hab : a.val / 3 = b.val / 3
        · have hf : (⟨a.val / 3, div_lt_of_lt_mul_left hN a.isLt⟩ : Fin k) = ⟨b.val / 3, div_lt_of_lt_mul_left hN b.isLt⟩ := Fin.ext hab
          grind
        · have hf : (⟨a.val / 3, div_lt_of_lt_mul_left hN a.isLt⟩ : Fin k) ≠ ⟨b.val / 3, div_lt_of_lt_mul_left hN b.isLt⟩ := fun he => hab (congrArg Fin.val he)
          grind
      rw [hceq] at hdec
      rw [← hdec, ← finSum_mul_right, ← finSum_mul_right]
      apply finSum_congr; intro t
      rw [hpq t r s]
    rw [hSwap]
    have p1 : ∀ r s a,
        finSum (3 * k) (fun b => finSum g (fun t =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b)) =
        finSum g (fun t => finSum (3 * k) (fun b =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b)) :=
      fun _ _ _ => finSum_comm (3 * k) g _
    rw [finSum_congr (fun r => finSum_congr (fun s => finSum_congr (fun a => p1 r s a)))]
    have p2 : ∀ r s,
        finSum (3 * k) (fun a => finSum g (fun t => finSum (3 * k) (fun b =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b))) =
        finSum g (fun t => finSum (3 * k) (fun a => finSum (3 * k) (fun b =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b))) :=
      fun _ _ => finSum_comm (3 * k) g _
    rw [finSum_congr (fun r => finSum_congr (fun s => p2 r s))]
    have p3 : ∀ r,
        finSum 3 (fun s => finSum g (fun t => finSum (3 * k) (fun a => finSum (3 * k) (fun b =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b)))) =
        finSum g (fun t => finSum 3 (fun s => finSum (3 * k) (fun a => finSum (3 * k) (fun b =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b)))) :=
      fun _ => finSum_comm 3 g _
    rw [finSum_congr p3, finSum_comm 3 g]
  · intro z hzne
    have hEval := bilinear_block_diag_eval hN hB (skewBasis (R := F)) Φ W.d w sym3_diag_over_ring z
    dsimp only [Q]
    dsimp only at hEval
    rw [hEval]
    have hpos : 0 < finSum (5 * k) (fun j =>
        (W.d ⟨j.val / 5, div_lt_of_lt_mul_left hB j.isLt⟩ *
         w ⟨j.val % 5, Nat.mod_lt _ hB⟩) * (z j * z j)) := by
      apply weighted_sum_sq_pos _ hzne
      intro j
      exact OrderedRing.mul_pos (hd _) (sym3Weight_pos _)
    grind
  · intro t z h1 h2
    apply wedge_kron_wedge_nonneg_of_eqs
    · rw [pairTensor_linear_param E (pOf t) (uFlat t) z,
          pairTensor_linear_param E (qOf t) (vFlat t) z, ← finSum_sub]
      rw [← h1]
      exact finSum_congr (fun j => by simp only [ℓ₁]; grind)
    · rw [pairTensor_linear_param E (pOf t) (vFlat t) z,
          pairTensor_linear_param E (qOf t) (uFlat t) z, ← finSum_add]
      rw [← h2]
      exact finSum_congr (fun j => by simp only [ℓ₂]; grind)

/-- Every `3 × k` block Gram scheme over any ordered field `F` (with any unrestricted finite square
count `q`) requires at least `(5 * k + 1) / 2 = ⌈5k / 2⌉` general products. -/
theorem gram3xK_lower_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {k g q : Nat} (S : GramScheme F 3 k g q) :
    (5 * k + 1) / 2 ≤ g := by
  have h5k : 5 * k ≤ 2 * g :=
    skewDecomp3xK_lower_bound S.toSkewDecomp (fun _ => OrderedRing.zero_lt_one)
  omega

/-- Exact general-product complexity `g(3, k) = (5 * k + 1) / 2 = ⌈5k / 2⌉` over any ordered field `F`:
matching constructive strict-ternary upper bound and universal lower bound across all finite square budgets. -/
theorem gram3xK_exact_min
    (F : Type u) [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    (k : Nat) :
    (∃ q : Nat, Nonempty (GramScheme F 3 k ((5 * k + 1) / 2) q)) ∧
    (∀ g q : Nat, Nonempty (GramScheme F 3 k g q) → (5 * k + 1) / 2 ≤ g) := by
  refine ⟨⟨8 * (k / 2) + 3 * (k % 2), ⟨scheme3xKOverRing F k⟩⟩, ?_⟩
  intro g q ⟨S⟩
  exact gram3xK_lower_bound S

/-- Explicit instantiation of `gram3xK_exact_min` over `Rat`. -/
theorem gram3xK_exact_min_rat (k : Nat) :
    (∃ q : Nat, Nonempty (GramScheme Rat 3 k ((5 * k + 1) / 2) q)) ∧
    (∀ g q : Nat, Nonempty (GramScheme Rat 3 k g q) → (5 * k + 1) / 2 ≤ g) :=
  gram3xK_exact_min Rat k

end LowerBound3xK

section StrassenRecursionComparison

/-- Algebraic Strassen-recursion comparison for `3 × 3`:
Trading `1` general product for `2` extra squares (`(8, 11)` vs naive `(9, 9)`) yields a strictly
larger recursive complexity ratio `8 / (B - 11) > 9 / (B - 9)` for every block growth factor
`B ∈ (11, 27)` (including Strassen's `B = 3^(log₂ 7) ≈ 21.85`, witnessed by `11^3 < 3^8`,
`2^8 < 7^3`, and `7 < 2^3`), and ties at `1 / 2` for `B = 27` (`ω = 3`). -/
theorem strassen_recursion_3x3_worse_than_naive
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    (B : F) (hB_low : 11 < B) (hB_high : B < 27) :
    (9 : F) / (B - 9) < (8 : F) / (B - 11) ∧
    (11 ^ 3 < 3 ^ 8 ∧ 2 ^ 8 < 7 ^ 3 ∧ 7 < 2 ^ 3) ∧
    (8 : F) / ((27 : F) - 11) = (9 : F) / ((27 : F) - 9) := by
  have hd9 : 0 < B - 9 := by grind
  have hd11 : 0 < B - 11 := by grind
  have hprod : 0 < (B - 9) * (B - 11) := OrderedRing.mul_pos hd9 hd11
  have hcross : ((9 : F) / (B - 9)) * ((B - 9) * (B - 11)) <
      ((8 : F) / (B - 11)) * ((B - 9) * (B - 11)) := by
    have hL : ((9 : F) / (B - 9)) * ((B - 9) * (B - 11)) = 9 * (B - 11) := by grind
    have hR : ((8 : F) / (B - 11)) * ((B - 9) * (B - 11)) = 8 * (B - 9) := by grind
    rw [hL, hR]
    grind
  refine ⟨(Field.IsOrdered.mul_lt_mul_iff_of_pos_right hprod).mp hcross, ?_, ?_⟩
  · decide
  · have h16 : ((27 : F) - 11) ≠ 0 := by
      have : (0 : F) < 1 := OrderedRing.zero_lt_one
      grind
    have h18 : ((27 : F) - 9) ≠ 0 := by
      have : (0 : F) < 1 := OrderedRing.zero_lt_one
      grind
    grind

/-- Algebraic Strassen-recursion comparison for `5 × 5`:
`(44, 35)` has a strictly larger recursive complexity ratio `44 / (B - 35) > 50 / (B - 25)` than
naive `(50, 25)` whenever `35 < B` and `3 * B < 325` (including Strassen's `B = 5^(log₂ 7) ≈ 91.69`,
witnessed by `35^3 < 5^8`, `2^8 < 7^3`, `7^6 < 2^17`, and `3^6 * 5^17 < 325^6`). -/
theorem strassen_recursion_5x5_worse_than_naive
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    (B : F) (hB_low : 35 < B) (hB_high : 3 * B < 325) :
    (50 : F) / (B - 25) < (44 : F) / (B - 35) ∧
    (35 ^ 3 < 5 ^ 8 ∧ 2 ^ 8 < 7 ^ 3 ∧ 7 ^ 6 < 2 ^ 17 ∧ 3 ^ 6 * 5 ^ 17 < 325 ^ 6) := by
  have hd25 : 0 < B - 25 := by grind
  have hd35 : 0 < B - 35 := by grind
  have hprod : 0 < (B - 25) * (B - 35) := OrderedRing.mul_pos hd25 hd35
  have hcross : ((50 : F) / (B - 25)) * ((B - 25) * (B - 35)) <
      ((44 : F) / (B - 35)) * ((B - 25) * (B - 35)) := by
    have hL : ((50 : F) / (B - 25)) * ((B - 25) * (B - 35)) = 50 * (B - 35) := by grind
    have hR : ((44 : F) / (B - 35)) * ((B - 25) * (B - 35)) = 44 * (B - 25) := by grind
    rw [hL, hR]
    grind
  exact ⟨(Field.IsOrdered.mul_lt_mul_iff_of_pos_right hprod).mp hcross, by decide⟩

end StrassenRecursionComparison

end GramObstructions
