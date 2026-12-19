-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.DiagonalRelation
import GramObstructions.EdgeSupport

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem edgeNormal {F : Type u} [Field F] (X : SatFrame F)
    (L R B : Mat F 4 4) (f : J → J) (inv : mul B R = eye F 4)
    (axis : ∀ i, OnAxis (act (c2 L) (planeP X (f i))) i)
    (diag : ∀ t p q, p ≠ q → mul (mul L (off X.W t)) R p q = 0) :
    ∃ (n : I → F) (s : J → F),
      (∀ i, n i ≠ 0) ∧ (∀ e, s e ≠ 0) ∧ ∀ e i,
        n i * mul (mul L (off X.W (X.f (f e)))) R i i =
          s e * ((if i = lo e then 1 else 0) - (if i = hi e then 1 else 0)) := by
  let d (e : J) (i : I) := mul (mul L (off X.W (X.f (f e)))) R i i
  have nz (r : J) : ∃ j, block X.W 1 j (X.f r) ≠ 0 := by
    classical
    apply Classical.byContradiction
    intro h
    have hz (j : J) : block X.W 1 j (X.f r) = 0 := by
      apply Classical.byContradiction
      intro hj
      exact h ⟨j, hj⟩
    have hd := congrFun (congrFun X.leftQ r) r
    simp only [mul, hz, Semiring.mul_zero, finSum_zero, eye] at hd
    exact (Field.zero_ne_one : (0 : F) ≠ 1) hd
  have support (e : J) (i : I) : d e i ≠ 0 ↔ i = lo e ∨ i = hi e :=
    edgeSupport X L R B inv (X.f (f e)) e (axis e) (nz (f e))
      (diag (X.f (f e))) i
  have distinct : ∀ e : J, lo e ≠ hi e := by decide
  have away (e : J) (i : I) (hl : i ≠ lo e) (hh : i ≠ hi e) : d e i = 0 := by
    classical
    apply Classical.byContradiction
    intro hn
    exact ((support e i).mp hn).elim hl hh
  obtain ⟨n, ⟨v, hv⟩, hrel⟩ := diagonalRelation X L R
  have zeroAdd (x : F) : 0 + x = x :=
    (Semiring.add_comm 0 x).trans (Semiring.add_zero x)
  let w (e : J) (i : I) := n i * d e i
  have pairSum (e : J) : w e (lo e) + w e (hi e) = 0 := by
    let a (i : I) := if i = lo e then w e (lo e) else 0
    let b (i : I) := if i = hi e then w e (hi e) else 0
    have split (i : I) : w e i = a i + b i := by
      by_cases hl : i = lo e
      · subst i
        simp only [a, b, ite_eq_left rfl, ite_eq_right (distinct e), Semiring.add_zero]
      by_cases hh : i = hi e
      · subst i
        simp only [a, b, ite_eq_right (Ne.symm (distinct e)), ite_eq_left rfl, zeroAdd]
      simp only [w, away e i hl hh, a, b, ite_eq_right hl, ite_eq_right hh,
        Semiring.mul_zero, zeroAdd]
    have ha : finSum 4 a = w e (lo e) := by
      rw [finSum_eq_single (lo e) a (fun i hi => by simp only [a, ite_eq_right hi])]
      simp only [a, ite_eq_left rfl]
    have hb : finSum 4 b = w e (hi e) := by
      rw [finSum_eq_single (hi e) b (fun i hi => by simp only [b, ite_eq_right hi])]
      simp only [b, ite_eq_left rfl]
    have h : finSum 4 (w e) = 0 := hrel (X.f (f e))
    rw [finSum_congr split, finSum_add, ha, hb] at h
    exact h
  have cancel {x y : F} (hy : y ≠ 0) (h : x * y = 0) : x = 0 := by
    have h' := congrArg (· * y⁻¹) h
    rwa [Semiring.mul_assoc, Field.mul_inv_cancel hy, Semiring.mul_one,
      Semiring.zero_mul] at h'
  have loNZ (e : J) : d e (lo e) ≠ 0 := (support e _).mpr (Or.inl rfl)
  have hiNZ (e : J) : d e (hi e) ≠ 0 := (support e _).mpr (Or.inr rfl)
  have pairZero (e : J) : n (lo e) = 0 ↔ n (hi e) = 0 := by
    have h : n (lo e) * d e (lo e) + n (hi e) * d e (hi e) = 0 := pairSum e
    constructor
    · intro hz
      rw [hz, Semiring.zero_mul, zeroAdd] at h
      exact cancel (hiNZ e) h
    · intro hz
      rw [hz, Semiring.zero_mul, Semiring.add_zero] at h
      exact cancel (loNZ e) h
  have covers : ∀ i j : I, i ≠ j → ∃ e : J,
      (i = lo e ∧ j = hi e) ∨ (i = hi e ∧ j = lo e) := by decide
  have hn (i : I) : n i ≠ 0 := by
    intro hz
    by_cases h : i = v
    · exact hv (h ▸ hz)
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := covers i v h
    · exact hv ((pairZero e).mp hz)
    · exact hv ((pairZero e).mpr hz)
  refine ⟨n, fun e => w e (lo e), hn, fun e h => hn _ (cancel (loNZ e) h), ?_⟩
  intro e i
  change w e i =
    w e (lo e) * ((if i = lo e then 1 else 0) - (if i = hi e then 1 else 0))
  by_cases hl : i = lo e
  · subst i
    simp only [ite_eq_right (distinct e)]
    grind
  by_cases hh : i = hi e
  · subst i
    simp only [ite_eq_right (Ne.symm (distinct e))]
    have h := pairSum e
    grind
  simp only [ite_eq_right hl, ite_eq_right hh]
  rw [show w e i = 0 by simp only [w, away e i hl hh, Semiring.mul_zero]]
  grind

#print axioms edgeNormal

end GramObstructions.C42
