-- SPDX-License-Identifier: Apache-2.0
import Init
import GramObstructions.LinearAlgebra
import GramObstructions.Scheme
import GramObstructions.Rect3xK

/-!
# Exact Signature Lower Bounds and Reference Schemes for `4 × k` Block Gram

Formalizes Kisu Yang's (`arXiv:2612.24224`) skew-signature lower bounds for `4 × k` real/ordered-field
block Gram schemes in pure `Init`, completely free of unproved paper assumptions:
- Singular case (`∀ t, pfaffian4 (W.C t) = 0`): rational wedge factorization of singular `4 × 4`
  skew matrices + `9`-dimensional orthogonal symmetric traceless basis ⇒ `9 * k ≤ 2 * g`.
- Nonsingular case (`∃ t₀, pfaffian4 (W.C t₀) ≠ 0`): explicit rational Darboux congruence normalizing
  `W.C t₀` to `K_{01} + K_{23}`, exterior-duality invariance of the target skew tensor, Yang's `π`
  projection annihilating `t₀`, and an `8`-dimensional integer negative eigenbasis of `G_π` ⇒
  `8 * k + 2 ≤ 2 * g`.
- Single-column `4 × 1` case: `6`-dimensional linear independence of the `6` skew basis matrices ⇒ `6 ≤ g`.
- Combined universal bound `row4LowerBound k ≤ g` (`L(1..4) = (6, 9, 13, 17)`, `L(k) = 4k + 1` for `k ≥ 2`)
  for all `WeightedSkewDecomp F 4 k g` with positive column weights `d c > 0` (which is essential for
  unnormalized orthogonal subspace projections in `SymmetryObstructions.lean`) and all `GramScheme F 4 k g q`.
- Kernel-checked positive controls: `scheme4x2` (`(10, 18)` strict-ternary) and `scheme4x4OverField`
  (Yang's `(18, 14)` dyadic scheme over any field `F` with `(2 : F) ≠ 0`, including `Rat`).
-/

namespace GramObstructions

open Std Lean.Grind

section PfaffianAndCongruence

/-- Pfaffian `c₀₁ c₂₃ - c₀₂ c₁₃ + c₀₃ c₁₂` of a `4 × 4` matrix (`det C = (pfaffian4 C)²` when `C` is skew). -/
def pfaffian4 {R : Type u} [CommRing R] (C : Fin 4 → Fin 4 → R) : R :=
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  C f0 f1 * C f2 f3 - C f0 f2 * C f1 f3 + C f0 f3 * C f1 f2

/-- Canonical symplectic form `J₄ = K_{01} + K_{23}` on `R^4`. -/
def symplecticJ4 {R : Type u} [CommRing R] (r s : Fin 4) : R :=
  match r.val, s.val with
  | 0, 1 => 1
  | 1, 0 => -1
  | 2, 3 => 1
  | 3, 2 => -1
  | _, _ => 0

private theorem finSum4_eq {R : Type u} [CommRing R] (g : Fin 4 → R) :
    finSum 4 g = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ := by
  simp only [finSum]
  grind

/-- Every singular `4 × 4` skew-symmetric matrix (`pfaffian4 C = 0`) over any field `F` factors
rationally as a single simple bivector `p ∧ q` (`C r s = p r * q s - q r * p s`). -/
theorem skew4_singular_to_wedge {F : Type u} [Field F] (C : Fin 4 → Fin 4 → F)
    (hdiag : ∀ r : Fin 4, C r r = 0)
    (hskew : ∀ r s : Fin 4, C s r = -C r s)
    (hpf : pfaffian4 C = 0) :
    ∃ p q : Fin 4 → F, ∀ r s : Fin 4, C r s = p r * q s - q r * p s := by
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  have h00 := hdiag f0; have h11 := hdiag f1; have h22 := hdiag f2; have h33 := hdiag f3
  have h10 := hskew f0 f1; have h20 := hskew f0 f2; have h30 := hskew f0 f3
  have h21 := hskew f1 f2; have h31 := hskew f1 f3; have h32 := hskew f2 f3
  dsimp only [pfaffian4] at hpf
  change C f0 f1 * C f2 f3 - C f0 f2 * C f1 f3 + C f0 f3 * C f1 f2 = 0 at hpf
  by_cases h01 : C f0 f1 ≠ 0
  · let p : Fin 4 → F := fun i =>
      match i.val with
      | 0 => 1
      | 1 => 0
      | 2 => -(C f1 f2) / C f0 f1
      | _ => -(C f1 f3) / C f0 f1
    let q : Fin 4 → F := fun i =>
      match i.val with
      | 0 => 0
      | 1 => C f0 f1
      | 2 => C f0 f2
      | _ => C f0 f3
    refine ⟨p, q, ?_⟩
    intro ⟨r, hr⟩ ⟨s, hs⟩
    match r, s with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      dsimp only [p, q]; change C _ _ = _; grind
    | r + 4, _ => omega
    | _, s + 4 => omega
  · have h01z : C f0 f1 = 0 := Classical.not_not.mp h01
    by_cases h02 : C f0 f2 ≠ 0
    · let p : Fin 4 → F := fun i =>
        match i.val with
        | 0 => 1
        | 1 => C f1 f2 / C f0 f2
        | 2 => 0
        | _ => -(C f2 f3) / C f0 f2
      let q : Fin 4 → F := fun i =>
        match i.val with
        | 0 => 0
        | 1 => 0
        | 2 => C f0 f2
        | _ => C f0 f3
      refine ⟨p, q, ?_⟩
      intro ⟨r, hr⟩ ⟨s, hs⟩
      match r, s with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
      | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
        dsimp only [p, q]; change C _ _ = _; grind
      | r + 4, _ => omega
      | _, s + 4 => omega
    · have h02z : C f0 f2 = 0 := Classical.not_not.mp h02
      by_cases h03 : C f0 f3 ≠ 0
      · let p : Fin 4 → F := fun i =>
          match i.val with
          | 0 => 1
          | 1 => C f1 f3 / C f0 f3
          | 2 => C f2 f3 / C f0 f3
          | _ => 0
        let q : Fin 4 → F := fun i =>
          match i.val with
          | 0 => 0
          | 1 => 0
          | 2 => 0
          | _ => C f0 f3
        refine ⟨p, q, ?_⟩
        intro ⟨r, hr⟩ ⟨s, hs⟩
        match r, s with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
        | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
          dsimp only [p, q]; change C _ _ = _; grind
        | r + 4, _ => omega
        | _, s + 4 => omega
      · have h03z : C f0 f3 = 0 := Classical.not_not.mp h03
        by_cases h12 : C f1 f2 ≠ 0
        · let p : Fin 4 → F := fun i =>
            match i.val with
            | 0 => 0
            | 1 => 1
            | 2 => 0
            | _ => -(C f2 f3) / C f1 f2
          let q : Fin 4 → F := fun i =>
            match i.val with
            | 0 => 0
            | 1 => 0
            | 2 => C f1 f2
            | _ => C f1 f3
          refine ⟨p, q, ?_⟩
          intro ⟨r, hr⟩ ⟨s, hs⟩
          match r, s with
          | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
          | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
            dsimp only [p, q]; change C _ _ = _; grind
          | r + 4, _ => omega
          | _, s + 4 => omega
        · have h12z : C f1 f2 = 0 := Classical.not_not.mp h12
          let p : Fin 4 → F := fun i =>
            match i.val with
            | 0 => 0
            | 1 => 0
            | 2 => 0
            | _ => -1
          let q : Fin 4 → F := fun i =>
            match i.val with
            | 0 => 0
            | 1 => C f1 f3
            | 2 => C f2 f3
            | _ => 0
          refine ⟨p, q, ?_⟩
          intro ⟨r, hr⟩ ⟨s, hs⟩
          match r, s with
          | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
          | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
            dsimp only [p, q]; change C _ _ = _; grind
          | r + 4, _ => omega
          | _, s + 4 => omega

/-- Explicit lower-triangular rational Darboux congruence when `C₀₁ ≠ 0` and `pfaffian4 C ≠ 0`. -/
private theorem darboux_of_c01_ne_zero {F : Type u} [Field F] (C : Fin 4 → Fin 4 → F)
    (hdiag : ∀ r : Fin 4, C r r = 0)
    (hskew : ∀ r s : Fin 4, C s r = -C r s)
    (h01 : C ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ 0)
    (hpf : pfaffian4 C ≠ 0) :
    ∃ M Minv : Fin 4 → Fin 4 → F,
      (∀ a b : Fin 4, finSum 4 (fun r => finSum 4 (fun s => M a r * M b s * C r s)) = symplecticJ4 a b) ∧
      (∀ a a' : Fin 4, finSum 4 (fun r => M a r * Minv r a') = if a = a' then 1 else 0) := by
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  have h00 := hdiag f0; have h11 := hdiag f1; have h22 := hdiag f2; have h33 := hdiag f3
  have h10 := hskew f0 f1; have h20 := hskew f0 f2; have h30 := hskew f0 f3
  have h21 := hskew f1 f2; have h31 := hskew f1 f3; have h32 := hskew f2 f3
  let pf := pfaffian4 C
  have hpfDef : pf = C f0 f1 * C f2 f3 - C f0 f2 * C f1 f3 + C f0 f3 * C f1 f2 := rfl
  let M : Fin 4 → Fin 4 → F := fun a r =>
    match a.val, r.val with
    | 0, 0 => 1 / C f0 f1
    | 1, 1 => 1
    | 2, 0 => C f1 f2 / pf
    | 2, 1 => -(C f0 f2) / pf
    | 2, 2 => C f0 f1 / pf
    | 3, 0 => C f1 f3 / C f0 f1
    | 3, 1 => -(C f0 f3) / C f0 f1
    | 3, 3 => 1
    | _, _ => 0
  let Minv : Fin 4 → Fin 4 → F := fun r a =>
    match r.val, a.val with
    | 0, 0 => C f0 f1
    | 1, 1 => 1
    | 2, 0 => -(C f1 f2)
    | 2, 1 => C f0 f2 / C f0 f1
    | 2, 2 => pf / C f0 f1
    | 3, 0 => -(C f1 f3)
    | 3, 1 => C f0 f3 / C f0 f1
    | 3, 3 => 1
    | _, _ => 0
  refine ⟨M, Minv, ?_, ?_⟩
  · intro ⟨a, ha⟩ ⟨b, hb⟩
    rw [finSum4_eq]
    simp only [finSum4_eq]
    match a, b with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      dsimp only [M, symplecticJ4]
      change _ = _
      grind
    | a + 4, _ => omega
    | _, b + 4 => omega
  · intro ⟨a, ha⟩ ⟨a', ha'⟩
    rw [finSum4_eq]
    match a, a' with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      dsimp only [M, Minv]
      have hp : pf ≠ 0 := hpf
      grind
    | a + 4, _ => omega
    | _, a' + 4 => omega

private theorem finSum4_perm {R : Type u} [CommRing R] (σ : Fin 4 → Fin 4)
    (h0123 : σ ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
      ((σ ⟨1, by decide⟩ = ⟨2, by decide⟩ ∧ σ ⟨2, by decide⟩ = ⟨1, by decide⟩ ∧ σ ⟨3, by decide⟩ = ⟨3, by decide⟩) ∨
       (σ ⟨1, by decide⟩ = ⟨3, by decide⟩ ∧ σ ⟨2, by decide⟩ = ⟨2, by decide⟩ ∧ σ ⟨3, by decide⟩ = ⟨1, by decide⟩)))
    (g : Fin 4 → R) :
    finSum 4 (fun r => g (σ r)) = finSum 4 g := by
  rw [finSum4_eq, finSum4_eq]
  rcases h0123 with ⟨h0, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;>
    (rw [h0, h1, h2, h3]; grind)

/-- Every nonsingular `4 × 4` skew-symmetric matrix (`pfaffian4 C ≠ 0`) over any field `F` is
congruent to `J₄ = K_{01} + K_{23}` via an invertible `4 × 4` matrix `M` (`M * Minv = I₄`). -/
theorem skew4_nonsingular_congruence {F : Type u} [Field F] (C : Fin 4 → Fin 4 → F)
    (hdiag : ∀ r : Fin 4, C r r = 0)
    (hskew : ∀ r s : Fin 4, C s r = -C r s)
    (hpf : pfaffian4 C ≠ 0) :
    ∃ M Minv : Fin 4 → Fin 4 → F,
      (∀ a b : Fin 4, finSum 4 (fun r => finSum 4 (fun s => M a r * M b s * C r s)) = symplecticJ4 a b) ∧
      (∀ a a' : Fin 4, finSum 4 (fun r => M a r * Minv r a') = if a = a' then 1 else 0) := by
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  by_cases h01 : C f0 f1 ≠ 0
  · exact darboux_of_c01_ne_zero C hdiag hskew h01 hpf
  · have h01z : C f0 f1 = 0 := Classical.not_not.mp h01
    by_cases h02 : C f0 f2 ≠ 0
    · let σ : Fin 4 → Fin 4 := fun i =>
        match i.val with
        | 0 => f0 | 1 => f2 | 2 => f1 | _ => f3
      have hσ_inv : ∀ r : Fin 4, σ (σ r) = r := by
        intro ⟨r, hr⟩
        match r with
        | 0 | 1 | 2 | 3 => rfl
        | r + 4 => omega
      have hσ_spec : σ f0 = f0 ∧ ((σ f1 = f2 ∧ σ f2 = f1 ∧ σ f3 = f3) ∨ (σ f1 = f3 ∧ σ f2 = f2 ∧ σ f3 = f1)) :=
        ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      let C' : Fin 4 → Fin 4 → F := fun i j => C (σ i) (σ j)
      have hpf' : pfaffian4 C' ≠ 0 := by
        dsimp only [pfaffian4, C', σ]
        dsimp only [pfaffian4] at hpf
        have h32 := hskew f2 f3
        grind
      obtain ⟨M', Minv', hJ, hI⟩ := darboux_of_c01_ne_zero C'
        (fun r => hdiag (σ r)) (fun r s => hskew (σ r) (σ s)) h02 hpf'
      refine ⟨fun a r => M' a (σ r), fun r a => Minv' (σ r) a, ?_, ?_⟩
      · intro a b
        have step : finSum 4 (fun r => finSum 4 (fun s => M' a (σ r) * M' b (σ s) * C r s)) =
            finSum 4 (fun r => finSum 4 (fun s => M' a r * M' b s * C' r s)) := by
          rw [← finSum4_perm σ hσ_spec]
          apply finSum_congr; intro r
          rw [← finSum4_perm σ hσ_spec]
          apply finSum_congr; intro s
          simp only [hσ_inv, C']
        rw [step, hJ a b]
      · intro a a'
        rw [← finSum4_perm σ hσ_spec]
        simp only [hσ_inv]
        exact hI a a'
    · have h02z : C f0 f2 = 0 := Classical.not_not.mp h02
      have h03 : C f0 f3 ≠ 0 := by
        intro h03z
        apply hpf
        dsimp only [pfaffian4]
        change C f0 f1 * C f2 f3 - C f0 f2 * C f1 f3 + C f0 f3 * C f1 f2 = 0
        grind
      let σ : Fin 4 → Fin 4 := fun i =>
        match i.val with
        | 0 => f0 | 1 => f3 | 2 => f2 | _ => f1
      have hσ_inv : ∀ r : Fin 4, σ (σ r) = r := by
        intro ⟨r, hr⟩
        match r with
        | 0 | 1 | 2 | 3 => rfl
        | r + 4 => omega
      have hσ_spec : σ f0 = f0 ∧ ((σ f1 = f2 ∧ σ f2 = f1 ∧ σ f3 = f3) ∨ (σ f1 = f3 ∧ σ f2 = f2 ∧ σ f3 = f1)) :=
        ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
      let C' : Fin 4 → Fin 4 → F := fun i j => C (σ i) (σ j)
      have hpf' : pfaffian4 C' ≠ 0 := by
        dsimp only [pfaffian4, C', σ]
        dsimp only [pfaffian4] at hpf
        have h21 := hskew f1 f2; have h31 := hskew f1 f3; have h32 := hskew f2 f3
        grind
      obtain ⟨M', Minv', hJ, hI⟩ := darboux_of_c01_ne_zero C'
        (fun r => hdiag (σ r)) (fun r s => hskew (σ r) (σ s)) h03 hpf'
      refine ⟨fun a r => M' a (σ r), fun r a => Minv' (σ r) a, ?_, ?_⟩
      · intro a b
        have step : finSum 4 (fun r => finSum 4 (fun s => M' a (σ r) * M' b (σ s) * C r s)) =
            finSum 4 (fun r => finSum 4 (fun s => M' a r * M' b s * C' r s)) := by
          rw [← finSum4_perm σ hσ_spec]
          apply finSum_congr; intro r
          rw [← finSum4_perm σ hσ_spec]
          apply finSum_congr; intro s
          simp only [hσ_inv, C']
        rw [step, hJ a b]
      · intro a a'
        rw [← finSum4_perm σ hσ_spec]
        simp only [hσ_inv]
        exact hI a a'

/-- Exterior-duality invariance of `skewBasis` under simultaneous row change-of-basis `M` and `Minvᵀ`
whenever `M * Minv = I_b`. -/
theorem skewBasis_congruence_duality {R : Type u} [CommRing R] {b : Nat}
    (M Minv : Fin b → Fin b → R)
    (hInv : ∀ a a' : Fin b, finSum b (fun r => M a r * Minv r a') = if a = a' then 1 else 0)
    (a b' a₁ a₂ : Fin b) :
    finSum b (fun r => finSum b (fun s => finSum b (fun r₁ => finSum b (fun r₂ =>
      M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂ * skewBasis r s r₁ r₂)))) =
    skewBasis a b' a₁ a₂ := by
  have innerCollapse : ∀ r s : Fin b,
      finSum b (fun r₁ => finSum b (fun r₂ =>
        M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂ * skewBasis r s r₁ r₂)) =
      (M a r * Minv r a₁) * (M b' s * Minv s a₂) -
      (M a r * Minv r a₂) * (M b' s * Minv s a₁) := by
    intro r s
    have splitSub :
        finSum b (fun r₁ => finSum b (fun r₂ =>
          M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂ * skewBasis r s r₁ r₂)) =
        finSum b (fun r₁ => finSum b (fun r₂ =>
          M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂ * (if r₁ = r ∧ r₂ = s then 1 else 0))) -
        finSum b (fun r₁ => finSum b (fun r₂ =>
          M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂ * (if r₁ = s ∧ r₂ = r then 1 else 0))) := by
      rw [← finSum_sub]
      apply finSum_congr; intro r₁
      rw [← finSum_sub]
      apply finSum_congr; intro r₂
      simp only [skewBasis]; grind
    rw [splitSub]
    have t1 : finSum b (fun r₁ => finSum b (fun r₂ =>
        M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂ * (if r₁ = r ∧ r₂ = s then (1 : R) else 0))) =
        (M a r * Minv r a₁) * (M b' s * Minv s a₂) := by
      rw [finSum_eq_single r]
      · rw [finSum_eq_single s]
        · grind
        · intro r₂ hr₂; grind
      · intro r₁ hr₁
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero b
        intro r₂; grind
    have t2 : finSum b (fun r₁ => finSum b (fun r₂ =>
        M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂ * (if r₁ = s ∧ r₂ = r then (1 : R) else 0))) =
        (M a r * Minv r a₂) * (M b' s * Minv s a₁) := by
      rw [finSum_eq_single s]
      · rw [finSum_eq_single r]
        · grind
        · intro r₂ hr₂; grind
      · intro r₁ hr₁
        rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero b
        intro r₂; grind
    rw [t1, t2]
  rw [finSum_congr (fun r => finSum_congr (fun s => innerCollapse r s))]
  have splitOuter :
      finSum b (fun r => finSum b (fun s =>
        (M a r * Minv r a₁) * (M b' s * Minv s a₂) -
        (M a r * Minv r a₂) * (M b' s * Minv s a₁))) =
      (finSum b (fun r => M a r * Minv r a₁)) * (finSum b (fun s => M b' s * Minv s a₂)) -
      (finSum b (fun r => M a r * Minv r a₂)) * (finSum b (fun s => M b' s * Minv s a₁)) := by
    have s1 : ∀ r : Fin b,
        finSum b (fun s =>
          (M a r * Minv r a₁) * (M b' s * Minv s a₂) -
          (M a r * Minv r a₂) * (M b' s * Minv s a₁)) =
        (M a r * Minv r a₁) * finSum b (fun s => M b' s * Minv s a₂) -
        (M a r * Minv r a₂) * finSum b (fun s => M b' s * Minv s a₁) := by
      intro r
      rw [finSum_sub, ← finSum_mul_left, ← finSum_mul_left]
    rw [finSum_congr s1, finSum_sub, ← finSum_mul_right, ← finSum_mul_right]
  rw [splitOuter, hInv a a₁, hInv b' a₂, hInv a a₂, hInv b' a₁]
  simp only [skewBasis]
  by_cases h1 : a = a₁ <;> by_cases h2 : b' = a₂ <;> by_cases h3 : a = a₂ <;> by_cases h4 : b' = a₁ <;> grind

/-- Apply a simultaneous row congruence `(M, Minv)` (`M * Minv = I_b`) to a `WeightedSkewDecomp`,
preserving all column weights `d c`. -/
def WeightedSkewDecomp.congruence
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {b k g : Nat} (W : WeightedSkewDecomp F b k g)
    (M Minv : Fin b → Fin b → F)
    (hInv : ∀ a a' : Fin b, finSum b (fun r => M a r * Minv r a') = if a = a' then 1 else 0) :
    WeightedSkewDecomp F b k g where
  d := W.d
  C t a b' := finSum b (fun r => finSum b (fun s => M a r * M b' s * W.C t r s))
  u t a₁ c₁ := finSum b (fun r₁ => Minv r₁ a₁ * W.u t r₁ c₁)
  v t a₂ c₂ := finSum b (fun r₂ => Minv r₂ a₂ * W.v t r₂ c₂)
  skew_diag t a := by
    have h2ne : (2 : F) ≠ 0 := two_ne_zero
    have hswap : finSum b (fun r => finSum b (fun s => M a r * M a s * W.C t r s)) =
        -finSum b (fun r => finSum b (fun s => M a r * M a s * W.C t r s)) := by
      conv => lhs; rw [finSum_comm b b]
      rw [← finSum_neg]
      apply finSum_congr; intro r
      rw [← finSum_neg]
      apply finSum_congr; intro s
      have hsk := W.skew_symm t r s
      grind
    grind
  skew_symm t a b' := by
    conv => lhs; rw [finSum_comm b b]
    rw [← finSum_neg]
    apply finSum_congr; intro r
    rw [← finSum_neg]
    apply finSum_congr; intro s
    have hsk := W.skew_symm t r s
    grind
  decomp a b' a₁ a₂ c₁ c₂ := by
    have expandTerm : ∀ t : Fin g,
        (finSum b (fun r => finSum b (fun s => M a r * M b' s * W.C t r s))) *
        ((finSum b (fun r₁ => Minv r₁ a₁ * W.u t r₁ c₁)) *
         (finSum b (fun r₂ => Minv r₂ a₂ * W.v t r₂ c₂)) -
         (finSum b (fun r₁ => Minv r₁ a₁ * W.v t r₁ c₁)) *
         (finSum b (fun r₂ => Minv r₂ a₂ * W.u t r₂ c₂))) =
        finSum b (fun r => finSum b (fun s => finSum b (fun r₁ => finSum b (fun r₂ =>
          (M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂) *
          (W.C t r s * (W.u t r₁ c₁ * W.v t r₂ c₂ - W.v t r₁ c₁ * W.u t r₂ c₂)))))) := by
      intro t
      have wExpand :
          (finSum b (fun r₁ => Minv r₁ a₁ * W.u t r₁ c₁)) *
          (finSum b (fun r₂ => Minv r₂ a₂ * W.v t r₂ c₂)) -
          (finSum b (fun r₁ => Minv r₁ a₁ * W.v t r₁ c₁)) *
          (finSum b (fun r₂ => Minv r₂ a₂ * W.u t r₂ c₂)) =
          finSum b (fun r₁ => finSum b (fun r₂ =>
            Minv r₁ a₁ * Minv r₂ a₂ *
            (W.u t r₁ c₁ * W.v t r₂ c₂ - W.v t r₁ c₁ * W.u t r₂ c₂))) := by
        have p1 :
            (finSum b (fun r₁ => Minv r₁ a₁ * W.u t r₁ c₁)) *
            (finSum b (fun r₂ => Minv r₂ a₂ * W.v t r₂ c₂)) =
            finSum b (fun r₁ => finSum b (fun r₂ =>
              Minv r₁ a₁ * Minv r₂ a₂ * (W.u t r₁ c₁ * W.v t r₂ c₂))) := by
          rw [← finSum_mul_right]
          apply finSum_congr; intro r₁
          rw [← finSum_mul_left]
          exact finSum_congr (fun _ => by grind)
        have p2 :
            (finSum b (fun r₁ => Minv r₁ a₁ * W.v t r₁ c₁)) *
            (finSum b (fun r₂ => Minv r₂ a₂ * W.u t r₂ c₂)) =
            finSum b (fun r₁ => finSum b (fun r₂ =>
              Minv r₁ a₁ * Minv r₂ a₂ * (W.v t r₁ c₁ * W.u t r₂ c₂))) := by
          rw [← finSum_mul_right]
          apply finSum_congr; intro r₁
          rw [← finSum_mul_left]
          exact finSum_congr (fun _ => by grind)
        rw [p1, p2, ← finSum_sub]
        apply finSum_congr; intro r₁
        rw [← finSum_sub]
        exact finSum_congr (fun _ => by grind)
      rw [wExpand, ← finSum_mul_right]
      apply finSum_congr; intro r
      rw [← finSum_mul_right]
      apply finSum_congr; intro s
      rw [← finSum_mul_left]
      apply finSum_congr; intro r₁
      rw [← finSum_mul_left]
      exact finSum_congr (fun _ => by grind)
    rw [finSum_congr expandTerm]
    have commAll :
        finSum g (fun t => finSum b (fun r => finSum b (fun s => finSum b (fun r₁ => finSum b (fun r₂ =>
          (M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂) *
          (W.C t r s * (W.u t r₁ c₁ * W.v t r₂ c₂ - W.v t r₁ c₁ * W.u t r₂ c₂))))))) =
        finSum b (fun r => finSum b (fun s => finSum b (fun r₁ => finSum b (fun r₂ =>
          (M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂) *
          finSum g (fun t => W.C t r s * (W.u t r₁ c₁ * W.v t r₂ c₂ - W.v t r₁ c₁ * W.u t r₂ c₂)))))) := by
      rw [finSum_comm g b]; apply finSum_congr; intro r
      rw [finSum_comm g b]; apply finSum_congr; intro s
      rw [finSum_comm g b]; apply finSum_congr; intro r₁
      rw [finSum_comm g b]; apply finSum_congr; intro r₂
      rw [← finSum_mul_left]
    rw [commAll]
    have applyW : ∀ r s r₁ r₂ : Fin b,
        (M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂) *
        finSum g (fun t => W.C t r s * (W.u t r₁ c₁ * W.v t r₂ c₂ - W.v t r₁ c₁ * W.u t r₂ c₂)) =
        (M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂ * skewBasis r s r₁ r₂) *
        (if c₁ = c₂ then W.d c₁ else 0) := by
      intro r s r₁ r₂
      rw [W.decomp r s r₁ r₂ c₁ c₂]
      grind
    have pullWeight :
        finSum b (fun r => finSum b (fun s => finSum b (fun r₁ => finSum b (fun r₂ =>
          (M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂) *
          finSum g (fun t => W.C t r s * (W.u t r₁ c₁ * W.v t r₂ c₂ - W.v t r₁ c₁ * W.u t r₂ c₂)))))) =
        (finSum b (fun r => finSum b (fun s => finSum b (fun r₁ => finSum b (fun r₂ =>
          M a r * M b' s * Minv r₁ a₁ * Minv r₂ a₂ * skewBasis r s r₁ r₂))))) *
        (if c₁ = c₂ then W.d c₁ else 0) := by
      rw [← finSum_mul_right]; apply finSum_congr; intro r
      rw [← finSum_mul_right]; apply finSum_congr; intro s
      rw [← finSum_mul_right]; apply finSum_congr; intro r₁
      rw [← finSum_mul_right]; apply finSum_congr; intro r₂
      exact applyW r s r₁ r₂
    rw [pullWeight, skewBasis_congruence_duality M Minv hInv a b' a₁ a₂]

end PfaffianAndCongruence

section Row4InertiaBounds

attribute [local instance] Ring.intCast in
private theorem finSum_intCast_r4 {F : Type u} [CommRing F] {n : Nat} (f : Fin n → Int) :
    ((finSum n f : Int) : F) = finSum n (fun i => ((f i : Int) : F)) := by
  induction n with
  | zero => simp only [finSum]; exact Ring.intCast_zero
  | succ n ih => simp only [finSum]; rw [Ring.intCast_add, ih]

attribute [local instance] Ring.intCast in
private theorem skewBasis_intCast_r4 {F : Type u} [CommRing F] {b : Nat} (r s r₁ r₂ : Fin b) :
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

/-- Nine pairwise-orthogonal `4 × 4` integer symmetric traceless basis matrices. -/
def symTraceless4Int (m : Fin 9) (r s : Fin 4) : Int :=
  match m.val, r.val, s.val with
  | 0, 0, 1 | 0, 1, 0 => 1
  | 1, 0, 2 | 1, 2, 0 => 1
  | 2, 0, 3 | 2, 3, 0 => 1
  | 3, 1, 2 | 3, 2, 1 => 1
  | 4, 1, 3 | 4, 3, 1 => 1
  | 5, 2, 3 | 5, 3, 2 => 1
  | 6, 0, 0 => 1
  | 6, 1, 1 => -1
  | 7, 0, 0 | 7, 1, 1 => 1
  | 7, 2, 2 => -2
  | 8, 0, 0 | 8, 1, 1 | 8, 2, 2 => 1
  | 8, 3, 3 => -3
  | _, _, _ => 0

/-- Positive norm-squared weights `(2,2,2,2,2,2,2,6,12)` of `symTraceless4Int`. -/
def sym4WeightInt (m : Fin 9) : Int :=
  if m.val = 8 then 12 else if m.val = 7 then 6 else 2

private def checkSym4DiagBool : Bool :=
  finAll 9 fun m₁ => finAll 9 fun m₂ =>
    (finSum 4 fun r => finSum 4 fun s => finSum 4 fun r₁ => finSum 4 fun r₂ =>
      skewBasis (R := Int) r s r₁ r₂ * symTraceless4Int m₁ r r₁ * symTraceless4Int m₂ s r₂) ==
    (if m₁ = m₂ then -(sym4WeightInt m₁) else 0)

private theorem checkSym4Diag_true : checkSym4DiagBool = true := by
  decide +kernel

attribute [local instance] Ring.intCast in
private theorem sym4_diag_over_ring {F : Type u} [CommRing F] (m₁ m₂ : Fin 9) :
    finSum 4 (fun r => finSum 4 (fun s => finSum 4 (fun r₁ => finSum 4 (fun r₂ =>
      skewBasis (R := F) r s r₁ r₂ *
      (symTraceless4Int m₁ r r₁ : F) *
      (symTraceless4Int m₂ s r₂ : F))))) =
    if m₁ = m₂ then -((sym4WeightInt m₁ : Int) : F) else 0 := by
  have hBool := finAll_eq_true (finAll_eq_true checkSym4Diag_true m₁) m₂
  have hInt := beq_iff_eq.mp hBool
  have hCast := congrArg (fun z : Int => (z : F)) hInt
  rw [finSum_intCast_r4] at hCast
  have hExpand :
      finSum 4 (fun r =>
        ((finSum 4 fun s => finSum 4 fun r₁ => finSum 4 fun r₂ =>
          skewBasis (R := Int) r s r₁ r₂ * symTraceless4Int m₁ r r₁ * symTraceless4Int m₂ s r₂ : Int) : F)) =
      finSum 4 (fun r => finSum 4 (fun s => finSum 4 (fun r₁ => finSum 4 (fun r₂ =>
        skewBasis (R := F) r s r₁ r₂ *
        (symTraceless4Int m₁ r r₁ : F) *
        (symTraceless4Int m₂ s r₂ : F))))) := by
    apply finSum_congr; intro r
    rw [finSum_intCast_r4]; apply finSum_congr; intro s
    rw [finSum_intCast_r4]; apply finSum_congr; intro r₁
    rw [finSum_intCast_r4]; apply finSum_congr; intro r₂
    rw [Ring.intCast_mul, Ring.intCast_mul, skewBasis_intCast_r4]
  rw [hExpand] at hCast
  by_cases hm : m₁ = m₂
  · subst hm; simp only [↓reduceIte, Ring.intCast_neg] at hCast ⊢; exact hCast
  · simp only [hm, ↓reduceIte, Ring.intCast_zero] at hCast ⊢; exact hCast

attribute [local instance] Ring.intCast in
private theorem sym4Weight_pos
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    (m : Fin 9) : (0 : F) < (sym4WeightInt m : F) := by
  have h1 : (0 : F) < 1 := OrderedRing.zero_lt_one
  by_cases h8 : m.val = 8
  · have hw : sym4WeightInt m = 12 := by unfold sym4WeightInt; omega
    rw [hw]
    have hc : ((12 : Int) : F) = 1+1+1+1+1+1+1+1+1+1+1+1 := by grind
    rw [hc]; grind
  · by_cases h7 : m.val = 7
    · have hw : sym4WeightInt m = 6 := by unfold sym4WeightInt; omega
      rw [hw]
      have hc : ((6 : Int) : F) = 1+1+1+1+1+1 := by grind
      rw [hc]; grind
    · have hw : sym4WeightInt m = 2 := by unfold sym4WeightInt; omega
      rw [hw]
      have hc : ((2 : Int) : F) = 1+1 := by grind
      rw [hc]; grind

attribute [local instance] Ring.intCast in
/-- Singular `4 × k` skew-inertia bound: if every output skew matrix `W.C t` is singular
(`pfaffian4 (W.C t) = 0`) and all column weights `W.d c` are positive, then `9 * k ≤ 2 * g`. -/
theorem skewDecomp4xK_singular_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {k g : Nat} (W : WeightedSkewDecomp F 4 k g)
    (hd : ∀ c : Fin k, 0 < W.d c)
    (hsing : ∀ t : Fin g, pfaffian4 (W.C t) = 0) :
    9 * k ≤ 2 * g := by
  have hN : 0 < 4 := by decide
  have hB : 0 < 9 := by decide
  let Φ : Fin 9 → Fin 4 → Fin 4 → F := fun m r r₁ => (symTraceless4Int m r r₁ : F)
  let w : Fin 9 → F := fun m => (sym4WeightInt m : F)
  let E : Fin (9 * k) → Fin 4 → Fin (4 * k) → F := fun j r a =>
    if a.val / 4 = j.val / 9 then
      Φ ⟨j.val % 9, Nat.mod_lt _ hB⟩ r ⟨a.val % 4, Nat.mod_lt _ hN⟩
    else 0
  let Z : (Fin (9 * k) → F) → Fin 4 → Fin (4 * k) → F := fun z r a =>
    finSum (9 * k) (fun j => E j r a * z j)
  let uFlat : Fin g → Fin (4 * k) → F := fun t a =>
    W.u t ⟨a.val % 4, Nat.mod_lt _ hN⟩ ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩
  let vFlat : Fin g → Fin (4 * k) → F := fun t a =>
    W.v t ⟨a.val % 4, Nat.mod_lt _ hN⟩ ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩
  have hwedge : ∀ t : Fin g, ∃ p q : Fin 4 → F,
      ∀ i j : Fin 4, W.C t i j = p i * q j - q i * p j :=
    fun t => skew4_singular_to_wedge (W.C t) (W.skew_diag t) (W.skew_symm t) (hsing t)
  let pOf : Fin g → Fin 4 → F := fun t => Classical.choose (hwedge t)
  let qOf : Fin g → Fin 4 → F := fun t => Classical.choose (Classical.choose_spec (hwedge t))
  have hpq : ∀ (t : Fin g) (i j : Fin 4), W.C t i j = pOf t i * qOf t j - qOf t i * pOf t j :=
    fun t => Classical.choose_spec (Classical.choose_spec (hwedge t))
  let Q : (Fin (9 * k) → F) → F := fun z =>
    finSum 4 (fun r => finSum 4 (fun s => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
      skewBasis r s ⟨a.val % 4, Nat.mod_lt _ hN⟩ ⟨b.val % 4, Nat.mod_lt _ hN⟩ *
      (if a.val / 4 = b.val / 4 then W.d ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) *
      Z z r a * Z z s b))))
  let qTerm : Fin g → (Fin (9 * k) → F) → F := fun t z =>
    finSum 4 (fun r => finSum 4 (fun s => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
      (pOf t r * qOf t s - qOf t r * pOf t s) *
      (uFlat t a * vFlat t b - vFlat t a * uFlat t b) *
      Z z r a * Z z s b))))
  let ℓ₁ : Fin g → Fin (9 * k) → F := fun t j =>
    pairTensor (pOf t) (uFlat t) (E j) - pairTensor (qOf t) (vFlat t) (E j)
  let ℓ₂ : Fin g → Fin (9 * k) → F := fun t j =>
    pairTensor (pOf t) (vFlat t) (E j) + pairTensor (qOf t) (uFlat t) (E j)
  apply sum_of_rank2_nonneg_bound Q qTerm ℓ₁ ℓ₂
  · intro z
    simp only [Q, qTerm]
    have hSwap :
        finSum 4 (fun r => finSum 4 (fun s => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
          skewBasis r s ⟨a.val % 4, Nat.mod_lt _ hN⟩ ⟨b.val % 4, Nat.mod_lt _ hN⟩ *
          (if a.val / 4 = b.val / 4 then W.d ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) *
          Z z r a * Z z s b)))) =
        finSum 4 (fun r => finSum 4 (fun s => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
          finSum g (fun t =>
            (pOf t r * qOf t s - qOf t r * pOf t s) *
            (uFlat t a * vFlat t b - vFlat t a * uFlat t b) *
            Z z r a * Z z s b))))) := by
      apply finSum_congr; intro r
      apply finSum_congr; intro s
      apply finSum_congr; intro a
      apply finSum_congr; intro b
      have hdec := W.decomp r s ⟨a.val % 4, Nat.mod_lt _ hN⟩ ⟨b.val % 4, Nat.mod_lt _ hN⟩
        ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ ⟨b.val / 4, div_lt_of_lt_mul_left hN b.isLt⟩
      have hceq : (if (⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ : Fin k) =
          ⟨b.val / 4, div_lt_of_lt_mul_left hN b.isLt⟩ then W.d ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) =
          (if a.val / 4 = b.val / 4 then W.d ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) := by
        by_cases hab : a.val / 4 = b.val / 4
        · have hf : (⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ : Fin k) = ⟨b.val / 4, div_lt_of_lt_mul_left hN b.isLt⟩ := Fin.ext hab
          grind
        · have hf : (⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ : Fin k) ≠ ⟨b.val / 4, div_lt_of_lt_mul_left hN b.isLt⟩ := fun he => hab (congrArg Fin.val he)
          grind
      rw [hceq] at hdec
      rw [← hdec, ← finSum_mul_right, ← finSum_mul_right]
      apply finSum_congr; intro t
      rw [hpq t r s]
    rw [hSwap]
    have p1 : ∀ r s a,
        finSum (4 * k) (fun b => finSum g (fun t =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b)) =
        finSum g (fun t => finSum (4 * k) (fun b =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b)) :=
      fun _ _ _ => finSum_comm (4 * k) g _
    rw [finSum_congr (fun r => finSum_congr (fun s => finSum_congr (fun a => p1 r s a)))]
    have p2 : ∀ r s,
        finSum (4 * k) (fun a => finSum g (fun t => finSum (4 * k) (fun b =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b))) =
        finSum g (fun t => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b))) :=
      fun _ _ => finSum_comm (4 * k) g _
    rw [finSum_congr (fun r => finSum_congr (fun s => p2 r s))]
    have p3 : ∀ r,
        finSum 4 (fun s => finSum g (fun t => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b)))) =
        finSum g (fun t => finSum 4 (fun s => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
          (pOf t r * qOf t s - qOf t r * pOf t s) *
          (uFlat t a * vFlat t b - vFlat t a * uFlat t b) * Z z r a * Z z s b)))) :=
      fun _ => finSum_comm 4 g _
    rw [finSum_congr p3, finSum_comm 4 g]
  · intro z hzne
    have hEval := bilinear_block_diag_eval hN hB (skewBasis (R := F)) Φ W.d w sym4_diag_over_ring z
    dsimp only [Q]
    dsimp only at hEval
    rw [hEval]
    have hpos : 0 < finSum (9 * k) (fun j =>
        (W.d ⟨j.val / 9, div_lt_of_lt_mul_left hB j.isLt⟩ *
         w ⟨j.val % 9, Nat.mod_lt _ hB⟩) * (z j * z j)) := by
      apply weighted_sum_sq_pos _ hzne
      intro j
      exact OrderedRing.mul_pos (hd _) (sym4Weight_pos _)
    grind
  · intro t z h1 h2
    apply wedge_kron_wedge_nonneg_of_eqs
    · rw [pairTensor_linear_param E (pOf t) (uFlat t) z,
          pairTensor_linear_param E (qOf t) (vFlat t) z, ← finSum_sub, ← h1]
      exact finSum_congr (fun _ => by simp only [ℓ₁]; grind)
    · rw [pairTensor_linear_param E (pOf t) (vFlat t) z,
          pairTensor_linear_param E (qOf t) (uFlat t) z, ← finSum_add, ← h2]
      exact finSum_congr (fun _ => by simp only [ℓ₂]; grind)

/-- Elementary `3 × 3` skew cross-product basis matrices `cross3Int t`. -/
def cross3Int (t i j : Fin 3) : Int :=
  if i.val = (t.val + 1) % 3 ∧ j.val = (t.val + 2) % 3 then -1
  else if j.val = (t.val + 1) % 3 ∧ i.val = (t.val + 2) % 3 then 1
  else 0

/-- Yang's skew projection `π : Λ²(F^4) → Λ²(F^3)` annihilating `J₄ = K₀₁ + K₂₃`. -/
def pi4Int (r s : Fin 4) (i j : Fin 3) : Int :=
  match r.val, s.val with
  | 0, 1 => cross3Int ⟨0, by decide⟩ i j
  | 0, 2 => cross3Int ⟨1, by decide⟩ i j
  | 0, 3 => cross3Int ⟨2, by decide⟩ i j
  | 1, 2 => -cross3Int ⟨2, by decide⟩ i j
  | 1, 3 => cross3Int ⟨1, by decide⟩ i j
  | 2, 3 => -cross3Int ⟨0, by decide⟩ i j
  | _, _ => 0

/-- Projected single-column kernel `G_π` (`12 × 12` symmetric operator on `F^3 ⊗ F^4`). -/
def piKernelInt (i j : Fin 3) (r₁ r₂ : Fin 4) : Int :=
  pi4Int r₁ r₂ i j - pi4Int r₂ r₁ i j

/-- `12 × 12` matrix presentation of `G_π` matching Yang's operator `G_π² = G_π + 2 I₁₂`, `tr(G_π) = 0`. -/
def piGramMat (a b : Fin 12) : Int :=
  piKernelInt ⟨a.val / 4, by omega⟩ ⟨b.val / 4, by omega⟩ ⟨a.val % 4, by omega⟩ ⟨b.val % 4, by omega⟩

/-- Kernel-checked verification that `G_π` is symmetric, traceless, and satisfies `G_π² = G_π + 2 I₁₂`
(eigenvalues `2` with multiplicity `4` and `-1` with multiplicity `8`). -/
theorem piGramMat_spectral_identities :
    (finSum 12 (fun a => piGramMat a a) = 0) ∧
    (∀ a b : Fin 12, piGramMat a b = piGramMat b a) ∧
    (∀ a b : Fin 12,
      finSum 12 (fun h => piGramMat a h * piGramMat h b) =
      piGramMat a b + (if a = b then 2 else 0)) := by
  decide +kernel

/-- Eight pairwise-orthogonal integer `-1`-eigenvectors of `G_π` spanning `ker(G_π + I₁₂)`. -/
def piNegBasisInt (m : Fin 8) (i : Fin 3) (r : Fin 4) : Int :=
  match m.val, i.val, r.val with
  | 0, 0, 0 | 1, 0, 1 | 2, 0, 2 | 3, 0, 3 => -2
  | 0, 1, 3 | 2, 1, 1 | 2, 2, 0 | 3, 2, 1
  | 4, 1, 0 | 4, 2, 1 | 5, 1, 1 | 6, 1, 2 | 7, 1, 3 | 7, 2, 2 => -1
  | 0, 2, 2 | 1, 1, 2 | 1, 2, 3 | 3, 1, 0 | 5, 2, 0 | 6, 2, 3 => 1
  | _, _, _ => 0

def piNegWeightInt (m : Fin 8) : Int :=
  if m.val < 4 then 6 else 2

private theorem checkPiDiag_true :
    (finAll 4 fun r => finAll 4 fun s => finAll 3 fun i => pi4Int r s i i == 0) = true := by
  decide +kernel

private theorem checkPiSkew_true :
    (finAll 4 fun r => finAll 4 fun s => finAll 3 fun i => finAll 3 fun j =>
      pi4Int r s j i == -pi4Int r s i j) = true := by
  decide +kernel

private theorem checkPiKill_true :
    (finAll 3 fun i => finAll 3 fun j =>
      (finSum 4 fun r => finSum 4 fun s => pi4Int r s i j * symplecticJ4 (R := Int) r s) == 0) = true := by
  decide +kernel

private theorem checkPiContract_true :
    (finAll 3 fun i => finAll 3 fun j => finAll 4 fun r₁ => finAll 4 fun r₂ =>
      (finSum 4 fun r => finSum 4 fun s => pi4Int r s i j * skewBasis (R := Int) r s r₁ r₂) ==
      piKernelInt i j r₁ r₂) = true := by
  decide +kernel

private theorem checkPiNegDiag_true :
    (finAll 8 fun m₁ => finAll 8 fun m₂ =>
      (finSum 3 fun i => finSum 3 fun j => finSum 4 fun r₁ => finSum 4 fun r₂ =>
        piKernelInt i j r₁ r₂ * piNegBasisInt m₁ i r₁ * piNegBasisInt m₂ j r₂) ==
      (if m₁ = m₂ then -(piNegWeightInt m₁) else 0)) = true := by
  decide +kernel

attribute [local instance] Ring.intCast in
private theorem symplecticJ4_intCast {F : Type u} [CommRing F] (r s : Fin 4) :
    ((symplecticJ4 (R := Int) r s : Int) : F) = symplecticJ4 (R := F) r s := by
  rcases r with ⟨rv, hrv⟩; rcases s with ⟨sv, hsv⟩
  match rv, sv with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    dsimp only [symplecticJ4]; grind
  | rv + 4, _ => omega
  | _, sv + 4 => omega

attribute [local instance] Ring.intCast in
private theorem pi_kill_J4_over_ring {F : Type u} [CommRing F] (i j : Fin 3) :
    finSum 4 (fun r => finSum 4 (fun s => (pi4Int r s i j : F) * symplecticJ4 (R := F) r s)) = 0 := by
  have hInt := beq_iff_eq.mp (finAll_eq_true (finAll_eq_true checkPiKill_true i) j)
  have hCast := congrArg (fun z : Int => (z : F)) hInt
  rw [Ring.intCast_zero, finSum_intCast_r4] at hCast
  rw [← hCast]
  apply finSum_congr; intro r
  rw [finSum_intCast_r4]
  apply finSum_congr; intro s
  rw [Ring.intCast_mul, symplecticJ4_intCast]

attribute [local instance] Ring.intCast in
private theorem pi_contract_skewBasis_over_ring {F : Type u} [CommRing F]
    (i j : Fin 3) (r₁ r₂ : Fin 4) :
    finSum 4 (fun r => finSum 4 (fun s => (pi4Int r s i j : F) * skewBasis (R := F) r s r₁ r₂)) =
    (piKernelInt i j r₁ r₂ : F) := by
  have hInt := beq_iff_eq.mp (finAll_eq_true (finAll_eq_true (finAll_eq_true (finAll_eq_true checkPiContract_true i) j) r₁) r₂)
  have hCast := congrArg (fun z : Int => (z : F)) hInt
  rw [finSum_intCast_r4] at hCast
  rw [← hCast]
  apply finSum_congr; intro r
  rw [finSum_intCast_r4]
  apply finSum_congr; intro s
  rw [Ring.intCast_mul, skewBasis_intCast_r4]

attribute [local instance] Ring.intCast in
private theorem pi_neg_diag_over_ring {F : Type u} [CommRing F] (m₁ m₂ : Fin 8) :
    finSum 3 (fun i => finSum 3 (fun j => finSum 4 (fun r₁ => finSum 4 (fun r₂ =>
      (piKernelInt i j r₁ r₂ : F) *
      (piNegBasisInt m₁ i r₁ : F) *
      (piNegBasisInt m₂ j r₂ : F))))) =
    if m₁ = m₂ then -((piNegWeightInt m₁ : Int) : F) else 0 := by
  have hInt := beq_iff_eq.mp (finAll_eq_true (finAll_eq_true checkPiNegDiag_true m₁) m₂)
  have hCast := congrArg (fun z : Int => (z : F)) hInt
  rw [finSum_intCast_r4] at hCast
  have hExpand :
      finSum 3 (fun i =>
        ((finSum 3 fun j => finSum 4 fun r₁ => finSum 4 fun r₂ =>
          piKernelInt i j r₁ r₂ * piNegBasisInt m₁ i r₁ * piNegBasisInt m₂ j r₂ : Int) : F)) =
      finSum 3 (fun i => finSum 3 (fun j => finSum 4 (fun r₁ => finSum 4 (fun r₂ =>
        (piKernelInt i j r₁ r₂ : F) *
        (piNegBasisInt m₁ i r₁ : F) *
        (piNegBasisInt m₂ j r₂ : F))))) := by
    apply finSum_congr; intro i
    rw [finSum_intCast_r4]; apply finSum_congr; intro j
    rw [finSum_intCast_r4]; apply finSum_congr; intro r₁
    rw [finSum_intCast_r4]; apply finSum_congr; intro r₂
    rw [Ring.intCast_mul, Ring.intCast_mul]
  rw [hExpand] at hCast
  by_cases hm : m₁ = m₂
  · subst hm; simp only [↓reduceIte, Ring.intCast_neg] at hCast ⊢; exact hCast
  · simp only [hm, ↓reduceIte, Ring.intCast_zero] at hCast ⊢; exact hCast

attribute [local instance] Ring.intCast in
private theorem piNegWeight_pos
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    (m : Fin 8) : (0 : F) < (piNegWeightInt m : F) := by
  unfold piNegWeightInt
  have h1 : (0 : F) < 1 := OrderedRing.zero_lt_one
  by_cases hm : m.val < 4
  · simp only [hm, ↓reduceIte]
    have hc : ((6 : Int) : F) = 1+1+1+1+1+1 := by grind
    rw [hc]; grind
  · simp only [hm, ↓reduceIte]
    have hc : ((2 : Int) : F) = 1+1 := by grind
    rw [hc]; grind

attribute [local instance] Ring.intCast in
/-- Nonsingular `4 × k` skew-inertia bound: if at least one output skew matrix `W.C t₀` has
`pfaffian4 (W.C t₀) ≠ 0` and all column weights `W.d c` are positive, then `8 * k + 2 ≤ 2 * g`. -/
theorem skewDecomp4xK_nonsingular_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {k g : Nat} (W : WeightedSkewDecomp F 4 k g)
    (hd : ∀ c : Fin k, 0 < W.d c)
    (hns : ∃ t₀ : Fin g, pfaffian4 (W.C t₀) ≠ 0) :
    8 * k + 2 ≤ 2 * g := by
  match g with
  | 0 =>
    obtain ⟨t₀, _⟩ := hns
    exact Fin.elim0 t₀
  | g' + 1 =>
    obtain ⟨t₀, ht₀⟩ := hns
    obtain ⟨M, Minv, hJ, hInv⟩ :=
      skew4_nonsingular_congruence (W.C t₀) (W.skew_diag t₀) (W.skew_symm t₀) ht₀
    let W' := W.congruence M Minv hInv
    let hPiDiag := checkPiDiag_true
    let hPiSkew := checkPiSkew_true
    let Ctilde : Fin (g' + 1) → Fin 3 → Fin 3 → F := fun t i j =>
      finSum 4 (fun r => finSum 4 (fun s => (pi4Int r s i j : F) * W'.C t r s))
    have hCtilde_diag : ∀ (t : Fin (g' + 1)) (i : Fin 3), Ctilde t i i = 0 := by
      intro t i
      simp only [Ctilde]
      rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero 4
      intro r
      rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero 4
      intro s
      have hz := beq_iff_eq.mp (finAll_eq_true (finAll_eq_true (finAll_eq_true hPiDiag r) s) i)
      rw [hz, Ring.intCast_zero]; grind
    have hCtilde_skew : ∀ (t : Fin (g' + 1)) (i j : Fin 3), Ctilde t j i = -Ctilde t i j := by
      intro t i j
      simp only [Ctilde]
      rw [← finSum_neg]; apply finSum_congr; intro r
      rw [← finSum_neg]; apply finSum_congr; intro s
      have hs := beq_iff_eq.mp (finAll_eq_true (finAll_eq_true (finAll_eq_true (finAll_eq_true hPiSkew r) s) i) j)
      rw [hs, Ring.intCast_neg]; grind
    have hCtilde_kill : ∀ i j : Fin 3, Ctilde t₀ i j = 0 := by
      intro i j
      simp only [Ctilde]
      have hEq : finSum 4 (fun r => finSum 4 (fun s => (pi4Int r s i j : F) * W'.C t₀ r s)) =
          finSum 4 (fun r => finSum 4 (fun s => (pi4Int r s i j : F) * symplecticJ4 (R := F) r s)) :=
        finSum_congr (fun r => finSum_congr (fun s => by rw [show W'.C t₀ r s = symplecticJ4 r s from hJ r s]))
      rw [hEq, pi_kill_J4_over_ring]
    have hProjectedDecomp : ∀ (i j : Fin 3) (r₁ r₂ : Fin 4) (c₁ c₂ : Fin k),
        finSum g' (fun t' =>
          Ctilde (skipIdx t₀ t') i j *
          (W'.u (skipIdx t₀ t') r₁ c₁ * W'.v (skipIdx t₀ t') r₂ c₂ -
           W'.v (skipIdx t₀ t') r₁ c₁ * W'.u (skipIdx t₀ t') r₂ c₂)) =
        (piKernelInt i j r₁ r₂ : F) * (if c₁ = c₂ then W.d c₁ else 0) := by
      intro i j r₁ r₂ c₁ c₂
      have hContract :
          finSum 4 (fun r => finSum 4 (fun s =>
            (pi4Int r s i j : F) *
            finSum (g' + 1) (fun t =>
              W'.C t r s * (W'.u t r₁ c₁ * W'.v t r₂ c₂ - W'.v t r₁ c₁ * W'.u t r₂ c₂)))) =
          finSum 4 (fun r => finSum 4 (fun s =>
            (pi4Int r s i j : F) * (skewBasis r s r₁ r₂ * (if c₁ = c₂ then W.d c₁ else 0)))) :=
        finSum_congr (fun r => finSum_congr (fun s => by rw [W'.decomp r s r₁ r₂ c₁ c₂]; rfl))
      have hRHS :
          finSum 4 (fun r => finSum 4 (fun s =>
            (pi4Int r s i j : F) * (skewBasis r s r₁ r₂ * (if c₁ = c₂ then W.d c₁ else 0)))) =
          (piKernelInt i j r₁ r₂ : F) * (if c₁ = c₂ then W.d c₁ else 0) := by
        rw [← pi_contract_skewBasis_over_ring i j r₁ r₂, ← finSum_mul_right]
        apply finSum_congr; intro r
        rw [← finSum_mul_right]
        exact finSum_congr (fun _ => by grind)
      have hLHS :
          finSum 4 (fun r => finSum 4 (fun s =>
            (pi4Int r s i j : F) *
            finSum (g' + 1) (fun t =>
              W'.C t r s * (W'.u t r₁ c₁ * W'.v t r₂ c₂ - W'.v t r₁ c₁ * W'.u t r₂ c₂)))) =
          finSum (g' + 1) (fun t =>
            Ctilde t i j * (W'.u t r₁ c₁ * W'.v t r₂ c₂ - W'.v t r₁ c₁ * W'.u t r₂ c₂)) := by
        have p1 : ∀ r s : Fin 4,
            (pi4Int r s i j : F) *
            finSum (g' + 1) (fun t =>
              W'.C t r s * (W'.u t r₁ c₁ * W'.v t r₂ c₂ - W'.v t r₁ c₁ * W'.u t r₂ c₂)) =
            finSum (g' + 1) (fun t =>
              ((pi4Int r s i j : F) * W'.C t r s) *
              (W'.u t r₁ c₁ * W'.v t r₂ c₂ - W'.v t r₁ c₁ * W'.u t r₂ c₂)) := by
          intro r s
          rw [← finSum_mul_left]
          exact finSum_congr (fun _ => by grind)
        rw [finSum_congr (fun r => finSum_congr (fun s => p1 r s))]
        have p2 : ∀ r : Fin 4,
            finSum 4 (fun s => finSum (g' + 1) (fun t =>
              ((pi4Int r s i j : F) * W'.C t r s) *
              (W'.u t r₁ c₁ * W'.v t r₂ c₂ - W'.v t r₁ c₁ * W'.u t r₂ c₂))) =
            finSum (g' + 1) (fun t => finSum 4 (fun s =>
              ((pi4Int r s i j : F) * W'.C t r s) *
              (W'.u t r₁ c₁ * W'.v t r₂ c₂ - W'.v t r₁ c₁ * W'.u t r₂ c₂))) :=
          fun _ => finSum_comm 4 (g' + 1) _
        rw [finSum_congr p2, finSum_comm 4 (g' + 1)]
        apply finSum_congr; intro t
        simp only [Ctilde]
        rw [← finSum_mul_right]
        apply finSum_congr; intro r
        rw [← finSum_mul_right]
      rw [hLHS, hRHS, finSum_extract t₀, hCtilde_kill i j] at hContract
      grind
    have hN : 0 < 4 := by decide
    have hB : 0 < 8 := by decide
    let K : Fin 3 → Fin 3 → Fin 4 → Fin 4 → F := fun i j r₁ r₂ => (piKernelInt i j r₁ r₂ : F)
    let Φ : Fin 8 → Fin 3 → Fin 4 → F := fun m i r₁ => (piNegBasisInt m i r₁ : F)
    let w : Fin 8 → F := fun m => (piNegWeightInt m : F)
    let E : Fin (8 * k) → Fin 3 → Fin (4 * k) → F := fun h i a =>
      if a.val / 4 = h.val / 8 then
        Φ ⟨h.val % 8, Nat.mod_lt _ hB⟩ i ⟨a.val % 4, Nat.mod_lt _ hN⟩
      else 0
    let Z : (Fin (8 * k) → F) → Fin 3 → Fin (4 * k) → F := fun z i a =>
      finSum (8 * k) (fun h => E h i a * z h)
    let uFlat : Fin g' → Fin (4 * k) → F := fun t' a =>
      W'.u (skipIdx t₀ t') ⟨a.val % 4, Nat.mod_lt _ hN⟩ ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩
    let vFlat : Fin g' → Fin (4 * k) → F := fun t' a =>
      W'.v (skipIdx t₀ t') ⟨a.val % 4, Nat.mod_lt _ hN⟩ ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩
    have hwedge : ∀ t' : Fin g', ∃ p q : Fin 3 → F,
        ∀ i j : Fin 3, Ctilde (skipIdx t₀ t') i j = p i * q j - q i * p j :=
      fun t' => skew3_to_wedge (Ctilde (skipIdx t₀ t')) (hCtilde_diag _) (hCtilde_skew _)
    let pOf : Fin g' → Fin 3 → F := fun t' => Classical.choose (hwedge t')
    let qOf : Fin g' → Fin 3 → F := fun t' => Classical.choose (Classical.choose_spec (hwedge t'))
    have hpq : ∀ (t' : Fin g') (i j : Fin 3),
        Ctilde (skipIdx t₀ t') i j = pOf t' i * qOf t' j - qOf t' i * pOf t' j :=
      fun t' => Classical.choose_spec (Classical.choose_spec (hwedge t'))
    let Q : (Fin (8 * k) → F) → F := fun z =>
      finSum 3 (fun i => finSum 3 (fun j => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
        K i j ⟨a.val % 4, Nat.mod_lt _ hN⟩ ⟨b.val % 4, Nat.mod_lt _ hN⟩ *
        (if a.val / 4 = b.val / 4 then W.d ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) *
        Z z i a * Z z j b))))
    let qTerm : Fin g' → (Fin (8 * k) → F) → F := fun t' z =>
      finSum 3 (fun i => finSum 3 (fun j => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
        (pOf t' i * qOf t' j - qOf t' i * pOf t' j) *
        (uFlat t' a * vFlat t' b - vFlat t' a * uFlat t' b) *
        Z z i a * Z z j b))))
    let ℓ₁ : Fin g' → Fin (8 * k) → F := fun t' h =>
      pairTensor (pOf t') (uFlat t') (E h) - pairTensor (qOf t') (vFlat t') (E h)
    let ℓ₂ : Fin g' → Fin (8 * k) → F := fun t' h =>
      pairTensor (pOf t') (vFlat t') (E h) + pairTensor (qOf t') (uFlat t') (E h)
    have h8k : 8 * k ≤ 2 * g' := by
      apply sum_of_rank2_nonneg_bound Q qTerm ℓ₁ ℓ₂
      · intro z
        simp only [Q, qTerm]
        have hSwap :
            finSum 3 (fun i => finSum 3 (fun j => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
              K i j ⟨a.val % 4, Nat.mod_lt _ hN⟩ ⟨b.val % 4, Nat.mod_lt _ hN⟩ *
              (if a.val / 4 = b.val / 4 then W.d ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) *
              Z z i a * Z z j b)))) =
            finSum 3 (fun i => finSum 3 (fun j => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
              finSum g' (fun t' =>
                (pOf t' i * qOf t' j - qOf t' i * pOf t' j) *
                (uFlat t' a * vFlat t' b - vFlat t' a * uFlat t' b) *
                Z z i a * Z z j b))))) := by
          apply finSum_congr; intro i
          apply finSum_congr; intro j
          apply finSum_congr; intro a
          apply finSum_congr; intro b
          have hdec := hProjectedDecomp i j ⟨a.val % 4, Nat.mod_lt _ hN⟩ ⟨b.val % 4, Nat.mod_lt _ hN⟩
            ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ ⟨b.val / 4, div_lt_of_lt_mul_left hN b.isLt⟩
          have hceq : (if (⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ : Fin k) =
              ⟨b.val / 4, div_lt_of_lt_mul_left hN b.isLt⟩ then W.d ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) =
              (if a.val / 4 = b.val / 4 then W.d ⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ else 0) := by
            by_cases hab : a.val / 4 = b.val / 4
            · have hf : (⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ : Fin k) = ⟨b.val / 4, div_lt_of_lt_mul_left hN b.isLt⟩ := Fin.ext hab
              grind
            · have hf : (⟨a.val / 4, div_lt_of_lt_mul_left hN a.isLt⟩ : Fin k) ≠ ⟨b.val / 4, div_lt_of_lt_mul_left hN b.isLt⟩ := fun he => hab (congrArg Fin.val he)
              grind
          rw [hceq] at hdec
          dsimp only [K]
          rw [← hdec, ← finSum_mul_right, ← finSum_mul_right]
          apply finSum_congr; intro t'
          rw [hpq t' i j]
        rw [hSwap]
        have p1 : ∀ i j a,
            finSum (4 * k) (fun b => finSum g' (fun t' =>
              (pOf t' i * qOf t' j - qOf t' i * pOf t' j) *
              (uFlat t' a * vFlat t' b - vFlat t' a * uFlat t' b) * Z z i a * Z z j b)) =
            finSum g' (fun t' => finSum (4 * k) (fun b =>
              (pOf t' i * qOf t' j - qOf t' i * pOf t' j) *
              (uFlat t' a * vFlat t' b - vFlat t' a * uFlat t' b) * Z z i a * Z z j b)) :=
          fun _ _ _ => finSum_comm (4 * k) g' _
        rw [finSum_congr (fun i => finSum_congr (fun j => finSum_congr (fun a => p1 i j a)))]
        have p2 : ∀ i j,
            finSum (4 * k) (fun a => finSum g' (fun t' => finSum (4 * k) (fun b =>
              (pOf t' i * qOf t' j - qOf t' i * pOf t' j) *
              (uFlat t' a * vFlat t' b - vFlat t' a * uFlat t' b) * Z z i a * Z z j b))) =
            finSum g' (fun t' => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
              (pOf t' i * qOf t' j - qOf t' i * pOf t' j) *
              (uFlat t' a * vFlat t' b - vFlat t' a * uFlat t' b) * Z z i a * Z z j b))) :=
          fun _ _ => finSum_comm (4 * k) g' _
        rw [finSum_congr (fun i => finSum_congr (fun j => p2 i j))]
        have p3 : ∀ i,
            finSum 3 (fun j => finSum g' (fun t' => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
              (pOf t' i * qOf t' j - qOf t' i * pOf t' j) *
              (uFlat t' a * vFlat t' b - vFlat t' a * uFlat t' b) * Z z i a * Z z j b)))) =
            finSum g' (fun t' => finSum 3 (fun j => finSum (4 * k) (fun a => finSum (4 * k) (fun b =>
              (pOf t' i * qOf t' j - qOf t' i * pOf t' j) *
              (uFlat t' a * vFlat t' b - vFlat t' a * uFlat t' b) * Z z i a * Z z j b)))) :=
          fun _ => finSum_comm 3 g' _
        rw [finSum_congr p3, finSum_comm 3 g']
      · intro z hzne
        have hEval := bilinear_block_diag_eval hN hB K Φ W.d w pi_neg_diag_over_ring z
        dsimp only [Q]
        dsimp only at hEval
        rw [hEval]
        have hpos : 0 < finSum (8 * k) (fun h =>
            (W.d ⟨h.val / 8, div_lt_of_lt_mul_left hB h.isLt⟩ *
             w ⟨h.val % 8, Nat.mod_lt _ hB⟩) * (z h * z h)) := by
          apply weighted_sum_sq_pos _ hzne
          intro h
          exact OrderedRing.mul_pos (hd _) (piNegWeight_pos _)
        grind
      · intro t' z h1 h2
        apply wedge_kron_wedge_nonneg_of_eqs
        · rw [pairTensor_linear_param E (pOf t') (uFlat t') z,
              pairTensor_linear_param E (qOf t') (vFlat t') z, ← finSum_sub, ← h1]
          exact finSum_congr (fun _ => by simp only [ℓ₁]; grind)
        · rw [pairTensor_linear_param E (pOf t') (vFlat t') z,
              pairTensor_linear_param E (qOf t') (uFlat t') z, ← finSum_add, ← h2]
          exact finSum_congr (fun _ => by simp only [ℓ₂]; grind)
    omega

/-- Six ordered upper-triangular edges of `Fin 4`. -/
private def edge4 (e : Fin 6) : Fin 4 × Fin 4 :=
  match e.val with
  | 0 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 2 => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 3 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 4 => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | _ => (⟨2, by decide⟩, ⟨3, by decide⟩)

private theorem edge4_skewBasis {F : Type u} [CommRing F] (e f : Fin 6) :
    skewBasis (R := F) (edge4 e).1 (edge4 e).2 (edge4 f).1 (edge4 f).2 =
    if e = f then 1 else 0 := by
  rcases e with ⟨ev, hev⟩; rcases f with ⟨fv, hfv⟩
  match ev, fv with
  | 0,0 | 0,1 | 0,2 | 0,3 | 0,4 | 0,5
  | 1,0 | 1,1 | 1,2 | 1,3 | 1,4 | 1,5
  | 2,0 | 2,1 | 2,2 | 2,3 | 2,4 | 2,5
  | 3,0 | 3,1 | 3,2 | 3,3 | 3,4 | 3,5
  | 4,0 | 4,1 | 4,2 | 4,3 | 4,4 | 4,5
  | 5,0 | 5,1 | 5,2 | 5,3 | 5,4 | 5,5 =>
    dsimp only [edge4, skewBasis]
    grind
  | ev + 6, _ => omega
  | _, fv + 6 => omega

/-- Exact `4 × 1` skew rank bound over any field `F`: since the `6` skew targets `K_{r,s}` on `F^4`
are linearly independent, every `WeightedSkewDecomp F 4 1 g` with `W.d 0 ≠ 0` satisfies `6 ≤ g`. -/
theorem skewDecomp4x1_lower_bound {F : Type u} [Field F]
    {g : Nat} (W : WeightedSkewDecomp F 4 1 g) (hd0 : W.d ⟨0, by decide⟩ ≠ 0) :
    6 ≤ g := by
  apply Classical.byContradiction
  intro hnot
  have hlt : g < 6 := by omega
  let c0 : Fin 1 := ⟨0, by decide⟩
  let A : Fin 6 → Fin g → F := fun e t => W.C t (edge4 e).1 (edge4 e).2
  let B : Fin g → Fin 6 → F := fun t f =>
    W.u t (edge4 f).1 c0 * W.v t (edge4 f).2 c0 -
    W.v t (edge4 f).1 c0 * W.u t (edge4 f).2 c0
  obtain ⟨x, ⟨f₀, hf₀⟩, hxker⟩ := homogeneous_system_nontrivial_kernel hlt B
  have hZero : finSum g (fun t => A f₀ t * finSum 6 (fun f => B t f * x f)) = 0 := by
    rw [finSum_congr (g := fun _ => 0)]; exact finSum_zero g
    intro t; rw [hxker t]; grind
  have hSwap :
      finSum g (fun t => A f₀ t * finSum 6 (fun f => B t f * x f)) =
      finSum 6 (fun f => (finSum g (fun t => A f₀ t * B t f)) * x f) := by
    have s1 : ∀ t : Fin g,
        A f₀ t * finSum 6 (fun f => B t f * x f) =
        finSum 6 (fun f => (A f₀ t * B t f) * x f) := by
      intro t; rw [← finSum_mul_left]; exact finSum_congr (fun _ => by grind)
    rw [finSum_congr s1, finSum_comm g 6]
    exact finSum_congr (fun f => finSum_mul_right g _ (x f))
  rw [hSwap, finSum_eq_single f₀] at hZero
  · have hDiag := W.decomp (edge4 f₀).1 (edge4 f₀).2 (edge4 f₀).1 (edge4 f₀).2 c0 c0
    rw [edge4_skewBasis f₀ f₀] at hDiag
    simp only [↓reduceIte] at hDiag
    change (finSum g fun t => A f₀ t * B t f₀) = 1 * W.d c0 at hDiag
    rw [hDiag] at hZero
    grind
  · intro f hf
    have hOff := W.decomp (edge4 f₀).1 (edge4 f₀).2 (edge4 f).1 (edge4 f).2 c0 c0
    rw [edge4_skewBasis f₀ f] at hOff
    simp only [hf.symm, ↓reduceIte] at hOff
    change (finSum g fun t => A f₀ t * B t f) = 0 * W.d c0 at hOff
    rw [hOff]; grind

/-- Universal signature lower bound `L(k)` for `4 × k` real/ordered-field block Gram:
`L(0) = 0`, `L(1) = 6`, and `L(k) = 4 * k + 1` for `k ≥ 2` (`L(1..4) = (6, 9, 13, 17)`). -/
def row4LowerBound (k : Nat) : Nat :=
  if k = 0 then 0 else if k = 1 then 6 else 4 * k + 1

/-- Universal lower bound `row4LowerBound k ≤ g` for every `WeightedSkewDecomp F 4 k g` with
strictly positive column weights `W.d c > 0` over any ordered field `F`. -/
theorem skewDecomp4xK_lower_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {k g : Nat} (W : WeightedSkewDecomp F 4 k g) (hd : ∀ c : Fin k, 0 < W.d c) :
    row4LowerBound k ≤ g := by
  unfold row4LowerBound
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]; omega
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [↓reduceIte]
      exact skewDecomp4x1_lower_bound W (Preorder.ne_of_gt (hd ⟨0, by decide⟩))
    · simp only [hk0, hk1, ↓reduceIte]
      have hk2 : 2 ≤ k := by omega
      by_cases hns : ∃ t₀ : Fin g, pfaffian4 (W.C t₀) ≠ 0
      · have h8k := skewDecomp4xK_nonsingular_bound W hd hns
        omega
      · have hsing : ∀ t : Fin g, pfaffian4 (W.C t) = 0 := by
          intro t
          apply Classical.byContradiction
          intro hne
          exact hns ⟨t, hne⟩
        have h9k := skewDecomp4xK_singular_bound W hd hsing
        omega

/-- Universal lower bound `row4LowerBound k ≤ g` for every `GramScheme F 4 k g q` over any ordered
field `F` and any unrestricted finite recursive-square budget `q`. -/
theorem gram4xK_lower_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {k g q : Nat} (S : GramScheme F 4 k g q) :
    row4LowerBound k ≤ g :=
  skewDecomp4xK_lower_bound S.toSkewDecomp (fun _ => OrderedRing.zero_lt_one)

theorem gram4x1_lower_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {g q : Nat} (S : GramScheme F 4 1 g q) : 6 ≤ g :=
  gram4xK_lower_bound S

theorem gram4x2_lower_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {g q : Nat} (S : GramScheme F 4 2 g q) : 9 ≤ g :=
  gram4xK_lower_bound S

theorem gram4x3_lower_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {g q : Nat} (S : GramScheme F 4 3 g q) : 13 ≤ g :=
  gram4xK_lower_bound S

theorem gram4x4_lower_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {g q : Nat} (S : GramScheme F 4 4 g q) : 17 ≤ g :=
  gram4xK_lower_bound S

/-- Every `4 × 4` block Gram scheme over an ordered field `F` whose output skew matrices `C_t` are
all singular (`pfaffian4 C_t = 0`, i.e. rank `≤ 2`) requires at least `18` general products. -/
theorem gram4x4_singular_lower_bound
    {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
    {g q : Nat} (S : GramScheme F 4 4 g q)
    (hsing : ∀ t : Fin g, pfaffian4 (S.toSkewDecomp.C t) = 0) :
    18 ≤ g := by
  have h36 := skewDecomp4xK_singular_bound S.toSkewDecomp (fun _ => OrderedRing.zero_lt_one) hsing
  omega

end Row4InertiaBounds


section Row4ReferenceSchemes

private def u4x2 (a : Fin 10) (b : Fin 4) (c : Fin 2) : Int :=
  match a.val, b.val, c.val with
  | 0, 0, 1 | 1, 1, 0 | 1, 2, 0 | 1, 3, 1 | 2, 3, 0 | 2, 3, 1 | 3, 2, 0 | 4, 2, 0
  | 5, 1, 1 | 7, 1, 1 | 7, 2, 0 | 9, 0, 0 => -1
  | 3, 2, 1 | 3, 3, 0 | 4, 0, 1 | 4, 3, 0 | 6, 0, 0 | 8, 1, 1 | 9, 0, 1 => 1
  | _, _, _ => 0

private def v4x2 (a : Fin 10) (b : Fin 4) (c : Fin 2) : Int :=
  match a.val, b.val, c.val with
  | 0, 0, 0 | 1, 1, 1 | 1, 2, 0 | 2, 2, 0 | 2, 3, 1 | 4, 0, 0 | 5, 0, 1 | 6, 1, 0
  | 7, 1, 0 | 9, 0, 1 => -1
  | 0, 2, 0 | 0, 2, 1 | 1, 3, 0 | 3, 3, 1 | 4, 2, 0 | 4, 3, 1 | 7, 1, 1 | 8, 1, 0
  | 8, 2, 0 | 8, 2, 1 | 9, 2, 0 => 1
  | _, _, _ => 0

private def w4x2 (a : Fin 18) (b : Fin 4) (c : Fin 2) : Int :=
  match a.val, b.val, c.val with
  | 0, 0, 0 | 1, 0, 1 | 2, 0, 1 | 3, 0, 0 | 3, 0, 1 | 4, 0, 0 | 4, 3, 0 | 5, 0, 1
  | 5, 2, 0 | 6, 2, 0 | 6, 3, 1 | 7, 2, 0 | 8, 3, 0 | 9, 1, 0 | 10, 1, 1 | 11, 1, 1
  | 12, 1, 0 | 12, 1, 1 | 13, 1, 0 | 13, 3, 0 | 14, 1, 1 | 14, 2, 0 | 15, 2, 1 | 16, 3, 0
  | 16, 3, 1 | 17, 3, 1 => 1
  | _, _, _ => 0

private def f4x2 (a : Fin 10) (b : Fin 4) (c : Fin 4) : Int :=
  match a.val, b.val, c.val with
  | 0, 0, 2 | 2, 0, 3 | 6, 0, 1 | 7, 1, 3 | 9, 0, 2 => -1
  | 1, 3, 1 | 2, 1, 3 | 2, 3, 2 | 3, 2, 3 | 4, 0, 3 | 5, 1, 0 | 7, 2, 1 | 8, 1, 2
  | 9, 3, 0 => 1
  | _, _, _ => 0

private def fRev4x2 (a : Fin 10) (b : Fin 4) (c : Fin 4) : Int :=
  match a.val, b.val, c.val with
  | 0, 2, 0 | 2, 3, 0 | 6, 1, 0 | 7, 3, 1 | 9, 2, 0 => -1
  | 1, 1, 3 | 2, 2, 3 | 2, 3, 1 | 3, 3, 2 | 4, 3, 0 | 5, 0, 1 | 7, 1, 2 | 8, 2, 1
  | 9, 0, 3 => 1
  | _, _, _ => 0

private def hSq4x2 (a : Fin 18) (b : Fin 4) (c : Fin 4) : Int :=
  match a.val, b.val, c.val with
  | 0, 0, 2 | 0, 0, 3 | 0, 2, 0 | 0, 3, 0 | 1, 0, 2 | 1, 2, 0 | 2, 0, 2 | 2, 2, 0
  | 5, 0, 3 | 5, 3, 0 | 6, 1, 3 | 6, 3, 1 | 8, 0, 3 | 8, 1, 3 | 8, 3, 0 | 8, 3, 1
  | 9, 1, 3 | 9, 3, 1 | 12, 1, 2 | 12, 2, 1 | 14, 1, 3 | 14, 3, 1 | 16, 2, 3 | 16, 3, 2 => -1
  | 0, 0, 0 | 1, 0, 0 | 1, 0, 3 | 1, 3, 0 | 2, 0, 3 | 2, 3, 0 | 3, 0, 2 | 3, 2, 0
  | 4, 0, 3 | 4, 3, 0 | 6, 0, 3 | 6, 3, 0 | 7, 0, 3 | 7, 1, 3 | 7, 2, 2 | 7, 3, 0
  | 7, 3, 1 | 8, 2, 3 | 8, 3, 2 | 8, 3, 3 | 9, 1, 1 | 9, 1, 2 | 9, 2, 1 | 10, 1, 1
  | 10, 1, 2 | 10, 2, 1 | 11, 1, 2 | 11, 2, 1 | 13, 1, 3 | 13, 3, 1 | 15, 2, 2 | 17, 3, 3 => 1
  | _, _, _ => 0

def u4x4 (a : Fin 18) (b : Fin 4) (c : Fin 4) : Int :=
  match a.val, b.val, c.val with
  | 0, 0, 1 | 0, 1, 0 | 3, 1, 3 | 4, 1, 1 | 4, 1, 2 | 6, 3, 1 | 7, 1, 3 | 8, 3, 1
  | 8, 3, 2 | 10, 3, 3 | 11, 0, 2 | 11, 2, 2 | 13, 0, 2 | 14, 0, 3 | 14, 2, 3 | 15, 1, 2
  | 17, 1, 1 => -2
  | 1, 1, 1 | 1, 1, 2 | 10, 1, 0 | 10, 1, 1 => -1
  | 1, 1, 0 | 1, 1, 3 | 10, 1, 2 | 10, 1, 3 => 1
  | 0, 0, 0 | 0, 1, 1 | 1, 0, 1 | 1, 0, 2 | 2, 3, 0 | 2, 3, 3 | 3, 0, 0 | 3, 2, 0
  | 3, 3, 3 | 4, 0, 1 | 4, 0, 2 | 5, 3, 0 | 6, 3, 0 | 7, 3, 3 | 8, 3, 0 | 8, 3, 3
  | 9, 2, 3 | 9, 3, 0 | 9, 3, 3 | 10, 3, 0 | 11, 0, 1 | 11, 2, 1 | 12, 2, 0 | 12, 2, 3
  | 12, 3, 0 | 12, 3, 3 | 13, 0, 1 | 13, 2, 1 | 14, 0, 0 | 14, 2, 0 | 15, 0, 1 | 15, 2, 1
  | 15, 3, 2 | 16, 0, 1 | 16, 2, 1 | 17, 0, 1 => 2
  | _, _, _ => 0

def v4x4 (a : Fin 18) (b : Fin 4) (c : Fin 4) : Int :=
  match a.val, b.val, c.val with
  | 0, 1, 0 | 0, 3, 3 | 3, 1, 0 | 3, 2, 3 | 3, 3, 3 | 4, 1, 2 | 4, 1, 3 | 5, 0, 2
  | 5, 0, 3 | 6, 0, 2 | 7, 0, 1 | 7, 0, 2 | 7, 1, 0 | 7, 1, 3 | 9, 0, 3 | 10, 0, 2
  | 15, 1, 1 | 15, 2, 2 | 15, 3, 2 | 17, 1, 0 | 17, 1, 1 | 17, 3, 2 | 17, 3, 3 => -2
  | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 1, 3 | 10, 1, 1 | 10, 1, 3 => -1
  | 10, 1, 0 | 10, 1, 2 => 1
  | 0, 1, 3 | 0, 3, 0 | 1, 3, 0 | 1, 3, 3 | 2, 0, 2 | 2, 0, 3 | 3, 0, 0 | 4, 3, 2
  | 4, 3, 3 | 5, 0, 0 | 5, 0, 1 | 6, 0, 1 | 7, 0, 0 | 7, 0, 3 | 7, 1, 1 | 7, 1, 2
  | 8, 0, 2 | 9, 0, 0 | 9, 2, 0 | 10, 0, 1 | 11, 2, 2 | 11, 3, 2 | 12, 0, 0 | 12, 2, 0
  | 13, 2, 2 | 13, 3, 1 | 13, 3, 2 | 14, 2, 3 | 14, 3, 3 | 15, 0, 1 | 16, 2, 1 | 16, 2, 2
  | 16, 3, 1 | 16, 3, 2 | 17, 1, 2 | 17, 1, 3 | 17, 3, 0 | 17, 3, 1 => 2
  | _, _, _ => 0

private def w4x4 (a : Fin 14) (b : Fin 4) (c : Fin 4) : Int :=
  match a.val, b.val, c.val with
  | 0, 1, 2 | 1, 1, 0 | 1, 1, 2 | 2, 1, 1 | 4, 3, 3 | 5, 1, 0 | 5, 1, 1 | 5, 1, 2
  | 5, 1, 3 | 8, 1, 0 | 9, 1, 3 | 11, 1, 0 | 11, 1, 1 | 13, 1, 0 | 13, 1, 3 => -2
  | 4, 1, 0 | 4, 1, 1 | 4, 1, 2 | 6, 1, 0 | 6, 1, 1 | 6, 1, 2 => -1
  | 4, 1, 3 | 6, 1, 3 => 1
  | 0, 0, 2 | 0, 2, 2 | 0, 3, 2 | 1, 1, 1 | 1, 1, 3 | 2, 0, 1 | 2, 2, 1 | 2, 3, 1
  | 3, 2, 0 | 4, 0, 2 | 6, 0, 1 | 6, 3, 0 | 7, 2, 2 | 8, 0, 0 | 8, 2, 0 | 8, 3, 0
  | 9, 0, 3 | 9, 2, 3 | 9, 3, 3 | 10, 2, 3 | 11, 1, 2 | 11, 1, 3 | 12, 2, 1 | 13, 1, 1
  | 13, 1, 2 => 2
  | _, _, _ => 0

private def f4x4 (a : Fin 18) (b : Fin 4) (c : Fin 4) : Int :=
  match a.val, b.val, c.val with
  | 0, 0, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 2 | 2, 2, 0 | 4, 1, 3 | 5, 1, 2 | 5, 3, 2
  | 6, 3, 0 | 6, 3, 1 | 6, 3, 3 | 7, 0, 0 | 7, 1, 0 | 8, 3, 0 | 8, 3, 1 | 9, 2, 0
  | 10, 1, 0 | 11, 2, 1 | 11, 2, 3 | 13, 0, 2 | 13, 1, 2 | 13, 3, 3 | 14, 2, 1 | 14, 2, 3
  | 15, 2, 1 | 15, 3, 3 | 17, 1, 3 | 17, 3, 3 => -4
  | 0, 2, 1 | 1, 1, 3 | 2, 0, 0 | 2, 1, 0 | 2, 3, 0 | 3, 0, 0 | 3, 1, 2 | 4, 1, 2
  | 5, 1, 0 | 5, 3, 0 | 6, 3, 2 | 8, 2, 0 | 8, 2, 1 | 9, 0, 0 | 9, 1, 2 | 9, 3, 2
  | 10, 1, 2 | 10, 3, 1 | 10, 3, 3 | 12, 2, 0 | 12, 2, 1 | 13, 2, 3 | 16, 0, 2 | 16, 1, 2 => 4
  | _, _, _ => 0

private def fRev4x4 (a : Fin 18) (b : Fin 4) (c : Fin 4) : Int :=
  match a.val, b.val, c.val with
  | 0, 1, 0 | 1, 0, 0 | 1, 1, 0 | 1, 2, 1 | 2, 0, 2 | 4, 3, 1 | 5, 2, 1 | 5, 2, 3
  | 6, 0, 3 | 6, 1, 3 | 6, 3, 3 | 7, 0, 0 | 7, 0, 1 | 8, 0, 3 | 8, 1, 3 | 9, 0, 2
  | 10, 0, 1 | 11, 1, 2 | 11, 3, 2 | 13, 2, 0 | 13, 2, 1 | 13, 3, 3 | 14, 1, 2 | 14, 3, 2
  | 15, 1, 2 | 15, 3, 3 | 17, 3, 1 | 17, 3, 3 => -4
  | 0, 1, 2 | 1, 3, 1 | 2, 0, 0 | 2, 0, 1 | 2, 0, 3 | 3, 0, 0 | 3, 2, 1 | 4, 2, 1
  | 5, 0, 1 | 5, 0, 3 | 6, 2, 3 | 8, 0, 2 | 8, 1, 2 | 9, 0, 0 | 9, 2, 1 | 9, 2, 3
  | 10, 1, 3 | 10, 2, 1 | 10, 3, 3 | 12, 0, 2 | 12, 1, 2 | 13, 3, 2 | 16, 2, 0 | 16, 2, 1 => 4
  | _, _, _ => 0

private def hSq4x4 (a : Fin 14) (b : Fin 4) (c : Fin 4) : Int :=
  match a.val, b.val, c.val with
  | 0, 1, 2 | 0, 2, 1 | 0, 3, 3 | 3, 0, 2 | 3, 2, 0 | 7, 2, 3 | 7, 3, 2 | 8, 0, 0
  | 8, 1, 2 | 8, 2, 1 | 10, 0, 0 | 10, 1, 2 | 10, 2, 1 | 10, 2, 3 | 10, 3, 2 | 12, 0, 2
  | 12, 1, 2 | 12, 2, 0 | 12, 2, 1 | 12, 3, 3 => -4
  | 1, 1, 2 | 1, 2, 1 | 1, 3, 3 | 5, 0, 0 | 5, 1, 2 | 5, 2, 1 => -1
  | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 | 5, 1, 1 | 5, 1, 3 | 5, 3, 1 | 11, 1, 1 | 11, 1, 3
  | 11, 3, 1 | 11, 3, 3 | 13, 0, 0 | 13, 0, 1 | 13, 1, 0 | 13, 1, 1 => 1
  | 2, 3, 3 | 3, 0, 0 | 3, 2, 2 | 4, 0, 0 | 4, 1, 2 | 4, 2, 1 | 4, 3, 3 | 6, 0, 0
  | 6, 1, 2 | 6, 2, 1 | 6, 3, 3 | 7, 2, 2 | 7, 3, 3 | 9, 0, 0 | 10, 2, 2 | 12, 2, 2 => 4
  | _, _, _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid4x2_bool :
    checkIntGramValid 4 2 10 18 1 u4x2 v4x2 w4x2 f4x2 fRev4x2 hSq4x2 = true := by
  decide +kernel

/-- Strict-ternary `4 × 2` Gram scheme with `10` general products and `18` recursive squares. -/
def scheme4x2 : GramScheme Int 4 2 10 18 where
  u := u4x2
  v := v4x2
  w := w4x2
  f := f4x2
  fRev := fRev4x2
  hSq := hSq4x2
  valid := checkIntGramValid_sound valid4x2_bool

theorem scheme4x2_ternary : IsTernaryScheme scheme4x2 :=
  checkTernaryScheme_sound (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem valid4x4_scaled16_bool :
    checkIntGramValid 4 4 18 14 16 u4x4 v4x4 w4x4 f4x4 fRev4x4 hSq4x4 = true := by
  decide +kernel

attribute [local instance] Ring.intCast in
/-- Kisu Yang's (`arXiv:2612.24224`) dyadic `4 × 4` Gram-18 scheme (`18` general products, `14`
recursive squares) over any field `F` in which `(2 : F) ≠ 0` (including `Rat` and `ℝ`). -/
def scheme4x4OverField (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) : GramScheme F 4 4 18 14 where
  u t r c := (u4x4 t r c : F)
  v t r c := (v4x4 t r c : F)
  w ℓ r c := (w4x4 ℓ r c : F)
  f t r s := (f4x4 t r s : F) / 16
  fRev t r s := (fRev4x4 t r s : F) / 16
  hSq ℓ r s := (hSq4x4 ℓ r s : F) / 16
  valid r s r₁ r₂ c₁ c₂ := by
    have h16ne : (16 : F) ≠ 0 := by
      have mul2_ne : ∀ x : F, x ≠ 0 → x * 2 ≠ 0 := by
        intro x hx hz
        have hcancel : (x * 2) * (2 : F)⁻¹ = 0 * (2 : F)⁻¹ := congrArg (· * (2 : F)⁻¹) hz
        rw [Semiring.mul_assoc, Field.mul_inv_cancel h2, Semiring.mul_one, Semiring.zero_mul] at hcancel
        exact hx hcancel
      have h4 : (2 : F) * 2 ≠ 0 := mul2_ne 2 h2
      have h8 : ((2 : F) * 2) * 2 ≠ 0 := mul2_ne _ h4
      have h16' : (((2 : F) * 2) * 2) * 2 ≠ 0 := mul2_ne _ h8
      have h16eq : (16 : F) = (((2 : F) * 2) * 2) * 2 := by grind
      rwa [h16eq]
    have hZ := checkIntGramValid_sound valid4x4_scaled16_bool r s r₁ r₂ c₁ c₂
    have hCast : ((finSum 18 (fun t =>
        f4x4 t r s * u4x4 t r₁ c₁ * v4x4 t r₂ c₂ +
        fRev4x4 t r s * v4x4 t r₁ c₁ * u4x4 t r₂ c₂) +
      finSum 14 (fun ℓ =>
        hSq4x4 ℓ r s * w4x4 ℓ r₁ c₁ * w4x4 ℓ r₂ c₂) : Int) : F) =
      (((if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (16 : Int) else 0) : Int) : F) :=
      congrArg (fun z : Int => (z : F)) hZ
    rw [Ring.intCast_add, finSum_intCast_r4, finSum_intCast_r4] at hCast
    have h1 : finSum 18 (fun t =>
        ((f4x4 t r s : F) / 16) * (u4x4 t r₁ c₁ : F) * (v4x4 t r₂ c₂ : F) +
        ((fRev4x4 t r s : F) / 16) * (v4x4 t r₁ c₁ : F) * (u4x4 t r₂ c₂ : F)) =
      (1 / 16 : F) * finSum 18 (fun i =>
        ((f4x4 i r s * u4x4 i r₁ c₁ * v4x4 i r₂ c₂ +
          fRev4x4 i r s * v4x4 i r₁ c₁ * u4x4 i r₂ c₂ : Int) : F)) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro t
      simp only [Ring.intCast_add, Ring.intCast_mul]
      grind
    have h2' : finSum 14 (fun ℓ =>
        ((hSq4x4 ℓ r s : F) / 16) * (w4x4 ℓ r₁ c₁ : F) * (w4x4 ℓ r₂ c₂ : F)) =
      (1 / 16 : F) * finSum 14 (fun i =>
        ((hSq4x4 i r s * w4x4 i r₁ c₁ * w4x4 i r₂ c₂ : Int) : F)) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro ℓ
      simp only [Ring.intCast_mul]
      grind
    rw [h1, h2']
    have hSum : (1 / 16 : F) * finSum 18 (fun i =>
        ((f4x4 i r s * u4x4 i r₁ c₁ * v4x4 i r₂ c₂ +
          fRev4x4 i r s * v4x4 i r₁ c₁ * u4x4 i r₂ c₂ : Int) : F)) +
      (1 / 16 : F) * finSum 14 (fun i =>
        ((hSq4x4 i r s * w4x4 i r₁ c₁ * w4x4 i r₂ c₂ : Int) : F)) =
      (1 / 16 : F) * (((if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (16 : Int) else 0) : Int) : F) := by
      rw [← Semiring.left_distrib, hCast]
    rw [hSum]
    by_cases hcond : r₁ = r ∧ r₂ = s ∧ c₁ = c₂
    · have hZ' : (if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (16 : Int) else 0) = 16 := by grind
      have hF' : (if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (1 : F) else 0) = 1 := by grind
      rw [hZ', hF']
      have hc16 : ((16 : Int) : F) = (16 : F) := by grind
      rw [hc16]
      grind
    · have hZ' : (if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (16 : Int) else 0) = 0 := by grind
      have hF' : (if r₁ = r ∧ r₂ = s ∧ c₁ = c₂ then (1 : F) else 0) = 0 := by grind
      rw [hZ', hF', Ring.intCast_zero]
      grind

/-- Explicit instantiation of Yang's `(18, 14)` `4 × 4` Gram scheme over `Rat`. -/
def scheme4x4Rat : GramScheme Rat 4 4 18 14 :=
  scheme4x4OverField Rat two_ne_zero

/-- Tight universal interval `[17, 18]` for unrestricted `4 × 4` block Gram over any ordered field `F`:
an explicit `(18, 14)` scheme exists, and every `(g, q)` scheme satisfies `17 ≤ g`. -/
theorem gram4x4_interval_17_18
    (F : Type u) [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] :
    Nonempty (GramScheme F 4 4 18 14) ∧
    (∀ g q : Nat, Nonempty (GramScheme F 4 4 g q) → 17 ≤ g) :=
  ⟨⟨scheme4x4OverField F two_ne_zero⟩, fun _ _ ⟨S⟩ => gram4x4_lower_bound S⟩

end Row4ReferenceSchemes

end GramObstructions
