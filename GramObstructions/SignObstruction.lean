-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.LinearAlgebra

namespace GramObstructions.C42

open Std Lean.Grind

/-- Normalized edge equations with vertex potentials for the mixed directions. -/
structure EdgeFrame (F : Type u) [Field F] where
  f : Fin 4 → Fin 4 → F
  a : Fin 4 → Fin 4 → F
  D : Fin 4 → Fin 4 → Fin 4 → F
  diag_ne_zero : ∀ i, f i i ≠ 0
  a_ne_zero : ∀ i j, i < j → a i j ≠ 0
  equation : ∀ i j p q, i < j → p < q →
    a i j * (D i p q - D j p q) =
      (a i j)^2 * (if i = p ∧ j = q then 1 else 0) +
        f i p * f j q - f i q * f j p

variable {F : Type u} [Field F]

/-- On a repeated edge both endpoint vectors are supported on its endpoints. -/
def Repeated (T : EdgeFrame F) (i j : Fin 4) : Prop :=
  ∀ p, p ≠ i → p ≠ j → T.f i p = 0 ∧ T.f j p = 0

private theorem eq_zero_of_mul {x y : F} (hx : x ≠ 0) (h : x * y = 0) : y = 0 := by
  have hc := congrArg (fun z => x⁻¹ * z) h
  simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel hx,
    Semiring.one_mul, Semiring.mul_zero] using hc

private theorem potentialEq (T : EdgeFrame F) {i j p q : Fin 4}
    (hij : i < j) (hpq : p < q) (hne : ¬ (i = p ∧ j = q))
    (hminor : T.f i p * T.f j q - T.f i q * T.f j p = 0) :
    T.D i p q = T.D j p q := by
  have h := T.equation i j p q hij hpq
  rw [ite_eq_right hne, Semiring.mul_zero] at h
  have hz : T.a i j * (T.D i p q - T.D j p q) = 0 := by grind
  have hdiff := eq_zero_of_mul (T.a_ne_zero i j hij) hz
  grind

private theorem repeatedPotential (T : EdgeFrame F) {i j p q : Fin 4}
    (hij : i < j) (hpq : p < q) (hne : ¬ (i = p ∧ j = q))
    (hr : Repeated T i j) : T.D i p q = T.D j p q := by
  apply potentialEq T hij hpq hne
  by_cases hp : p = i ∨ p = j
  · have hq : q ≠ i ∧ q ≠ j := by
      rcases hp with hp | hp <;> omega
    obtain ⟨hi, hj⟩ := hr q hq.1 hq.2
    rw [hi, hj]
    grind
  · have hpi : p ≠ i := fun h => hp (Or.inl h)
    have hpj : p ≠ j := fun h => hp (Or.inr h)
    obtain ⟨hi, hj⟩ := hr p hpi hpj
    rw [hi, hj]
    grind

private theorem diagonalProduct (T : EdgeFrame F) {i j : Fin 4}
    (hij : i < j) (hD : T.D i i j = T.D j i j)
    (hcross : T.f i j * T.f j i = 0) :
    T.f i i * T.f j j = -(T.a i j * T.a i j) := by
  have h := T.equation i j i j hij hij
  rw [ite_eq_left ⟨rfl, rfl⟩, hD, hcross] at h
  grind

private theorem noTriangle (ns : ∀ x : F, x*x ≠ -1) {d e f a b c : F}
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hde : d*e = -(a*a)) (hdf : d*f = -(b*b)) (hef : e*f = -(c*c)) :
    False := by
  have hne : d*e*f ≠ 0 := by
    intro hz
    exact hf (eq_zero_of_mul (fun h => he (eq_zero_of_mul hd h)) hz)
  have hs : (a*b*c)*(a*b*c) = -((d*e*f)*(d*e*f)) := by
    calc
      (a*b*c)*(a*b*c) = -((-(a*a)) * (-(b*b)) * (-(c*c))) := by grind
      _ = -((d*e) * (d*f) * (e*f)) := by rw [← hde, ← hdf, ← hef]
      _ = -((d*e*f)*(d*e*f)) := by grind
  have hi := Field.mul_inv_cancel hne
  apply ns ((a*b*c) * (d*e*f)⁻¹)
  calc
    _ = ((a*b*c)*(a*b*c)) * ((d*e*f)⁻¹ * (d*e*f)⁻¹) := by grind
    _ = -(((d*e*f)*(d*e*f)) * ((d*e*f)⁻¹ * (d*e*f)⁻¹)) := by rw [hs]; grind
    _ = -(((d*e*f)*(d*e*f)⁻¹) * ((d*e*f)*(d*e*f)⁻¹)) := by grind
    _ = -1 := by rw [hi]; grind

/-- A star of repeated edges forces three incompatible leaf products. -/
theorem noStar (T : EdgeFrame F) (ns : ∀ x : F, x*x ≠ -1)
    (r01 : Repeated T 0 1) (r02 : Repeated T 0 2) (r03 : Repeated T 0 3) : False := by
  have leafPotential (p q : Fin 4) (hp : p ≠ 0) (hpq : p < q) :
      T.D 0 p q = T.D 1 p q ∧ T.D 0 p q = T.D 2 p q ∧ T.D 0 p q = T.D 3 p q := by
    have hne (j : Fin 4) : ¬ ((0 : Fin 4) = p ∧ j = q) := fun h => hp h.1.symm
    exact ⟨repeatedPotential T (by decide) hpq (hne 1) r01,
      repeatedPotential T (by decide) hpq (hne 2) r02,
      repeatedPotential T (by decide) hpq (hne 3) r03⟩
  obtain ⟨h1, h2, _⟩ := leafPotential 1 2 (by decide) (by decide)
  obtain ⟨h1', _, h3⟩ := leafPotential 1 3 (by decide) (by decide)
  obtain ⟨_, h2', h3'⟩ := leafPotential 2 3 (by decide) (by decide)
  have h12 := diagonalProduct T (i := 1) (j := 2) (by decide) (h1.symm.trans h2) (by
    rw [(r01 2 (by decide) (by decide)).2, Semiring.zero_mul])
  have h13 := diagonalProduct T (i := 1) (j := 3) (by decide) (h1'.symm.trans h3) (by
    rw [(r01 3 (by decide) (by decide)).2, Semiring.zero_mul])
  have h23 := diagonalProduct T (i := 2) (j := 3) (by decide) (h2'.symm.trans h3') (by
    rw [(r02 3 (by decide) (by decide)).2, Semiring.zero_mul])
  exact noTriangle ns (T.diag_ne_zero 1) (T.diag_ne_zero 2) (T.diag_ne_zero 3)
    h12 h13 h23

/-- A path of repeated edges forces incompatible products on the triangle 0, 1, 3. -/
theorem noPath (T : EdgeFrame F) (ns : ∀ x : F, x*x ≠ -1)
    (r01 : Repeated T 0 1) (r12 : Repeated T 1 2) (r23 : Repeated T 2 3) : False := by
  have pathPotential (p q : Fin 4) (hpq : p < q)
      (n01 : ¬ ((0 : Fin 4) = p ∧ (1 : Fin 4) = q))
      (n12 : ¬ ((1 : Fin 4) = p ∧ (2 : Fin 4) = q))
      (n23 : ¬ ((2 : Fin 4) = p ∧ (3 : Fin 4) = q)) :
      T.D 0 p q = T.D 3 p q ∧ T.D 1 p q = T.D 3 p q := by
    have h01 := repeatedPotential T (by decide) hpq n01 r01
    have h12 := repeatedPotential T (by decide) hpq n12 r12
    have h23 := repeatedPotential T (by decide) hpq n23 r23
    exact ⟨h01.trans (h12.trans h23), h12.trans h23⟩
  have h13 := (pathPotential 1 3 (by decide) (by decide) (by decide) (by decide))
  have h03 := (pathPotential 0 3 (by decide) (by decide) (by decide) (by decide)).1
  have f03 := (r01 3 (by decide) (by decide)).1
  have f30 := (r23 0 (by decide) (by decide)).2
  have f31 := (r23 1 (by decide) (by decide)).2
  have f01 : T.f 0 1 = 0 := by
    have h := T.equation 0 3 1 3 (by decide) (by decide)
    rw [ite_eq_right (by decide : ¬ ((0 : Fin 4) = 1 ∧ (3 : Fin 4) = 3)),
      h13.1, f03] at h
    have hz : T.f 3 3 * T.f 0 1 = 0 := by grind
    exact eq_zero_of_mul (T.diag_ne_zero 3) hz
  -- In coordinate 01, the two edges through vertex 3 connect vertices 0 and 1.
  have d03 : T.D 0 0 1 = T.D 3 0 1 := by
    apply potentialEq T (by decide) (by decide) (by decide)
    rw [f30, f31]
    grind
  have d13 : T.D 1 0 1 = T.D 3 0 1 := by
    apply potentialEq T (by decide) (by decide) (by decide)
    rw [f30, f31]
    grind
  have p01 := diagonalProduct T (i := 0) (j := 1) (by decide) (d03.trans d13.symm) (by
    rw [f01, Semiring.zero_mul])
  have p03 := diagonalProduct T (i := 0) (j := 3) (by decide) h03 (by
    rw [f03, Semiring.zero_mul])
  have p13 := diagonalProduct T (i := 1) (j := 3) (by decide) h13.2 (by
    rw [f31, Semiring.mul_zero])
  exact noTriangle ns (T.diag_ne_zero 0) (T.diag_ne_zero 1) (T.diag_ne_zero 3)
    p01 p03 p13

end GramObstructions.C42
