-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.TreeCut
import GramObstructions.LastPair

namespace GramObstructions.C42

open Std Lean.Grind

private theorem treeDiagonalPair : ∀ a b : I, a ≠ b →
    ∃ k : J, (lo k = a ∧ hi k = b) ∨ (lo k = b ∧ hi k = a) := by
  decide

private theorem treeDiagonalIndices : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide

theorem treeDiagonal {F : Type u} [Field F] (v : Mat F 4 4) (good : J → Prop)
    (axis : ∀ e, good e → OnAxis (wedge (v (lo e)) (v (hi e))) e)
    (cut : ∀ z : I → F, (∀ e, good e → z (lo e) = z (hi e)) → ∀ i j, z i = z j) :
    (∀ i, v i i ≠ 0) ∧ ∀ i j, Adj good i j → ∀ p, p ≠ i → p ≠ j →
      v i p = 0 ∧ v j p = 0 := by
  have edgeData (i j : I) (h : Adj good i j) :
      (∀ p, p ≠ i → p ≠ j → v i p = 0 ∧ v j p = 0) ∧
        v i i * v j j - v j i * v i j ≠ 0 := by
    obtain ⟨e, he, ends⟩ := h
    let a := lo e
    let b := hi e
    let x := v a
    let y := v b
    let minor (s t : I) := x s * y t - y s * x t
    have pivot : minor a b ≠ 0 := (axis e he).1
    have cross (s t : I) (hst : s ≠ t) (ht : t ≠ a) (hu : t ≠ b) :
        minor s t = 0 := by
      obtain ⟨k, hk⟩ := treeDiagonalPair s t hst
      have hke : k ≠ e := by
        intro eq
        subst k
        rcases hk with ⟨_, hh⟩ | ⟨hl, _⟩
        · exact hu hh.symm
        · exact ht hl.symm
      have hz : minor (lo k) (hi k) = 0 := (axis e he).2 k hke
      rcases hk with ⟨hl, hh⟩ | ⟨hl, hh⟩
      · rwa [hl, hh] at hz
      · rw [hl, hh] at hz
        dsimp only [minor] at hz ⊢
        grind
    have supported (p : I) (hpa : p ≠ a) (hpb : p ≠ b) : x p = 0 ∧ y p = 0 := by
      have ha := cross a p (Ne.symm hpa) hpa hpb
      have hb := cross b p (Ne.symm hpb) hpa hpb
      have hx : minor a b * x p = 0 := by
        calc
          minor a b * x p = x b * minor a p - x a * minor b p := by
            dsimp only [minor]
            grind
          _ = 0 := by rw [ha, hb]; grind
      have hy : minor a b * y p = 0 := by
        calc
          minor a b * y p = y b * minor a p - y a * minor b p := by
            dsimp only [minor]
            grind
          _ = 0 := by rw [ha, hb]; grind
      constructor
      · by_cases hn : x p = 0
        · exact hn
        · have hc := congrArg (· * (x p)⁻¹) hx
          rw [Semiring.mul_assoc, Field.mul_inv_cancel hn, Semiring.mul_one,
            Semiring.zero_mul] at hc
          exact False.elim (pivot hc)
      · by_cases hn : y p = 0
        · exact hn
        · have hc := congrArg (· * (y p)⁻¹) hy
          rw [Semiring.mul_assoc, Field.mul_inv_cancel hn, Semiring.mul_one,
            Semiring.zero_mul] at hc
          exact False.elim (pivot hc)
    change (a = i ∧ b = j) ∨ (a = j ∧ b = i) at ends
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨supported, pivot⟩
    · refine ⟨fun p hp hq => (supported p hq hp).symm, ?_⟩
      dsimp only [minor, x, y] at pivot
      intro hz
      apply pivot
      grind
  have support (i j : I) (h : Adj good i j) :
      ∀ p, p ≠ i → p ≠ j → v i p = 0 ∧ v j p = 0 := (edgeData i j h).1
  have transfer {i j : I} (h : Adj good i j) (hz : v i j = 0) : v j j ≠ 0 := by
    intro hd
    apply (edgeData i j h).2
    rw [hz, hd]
    grind
  obtain ⟨f, inj, surj, h01, h12, hlast⟩ := treeCut good cut
  have fne {s t : I} (h : s ≠ t) : f s ≠ f t := fun eq => h (inj s t eq)
  have z10 : v (f 1) (f 0) = 0 :=
    (support _ _ h12 _ (fne (by decide)) (fne (by decide))).1
  have z12 : v (f 1) (f 2) = 0 :=
    (support _ _ h01 _ (fne (by decide)) (fne (by decide))).2
  have d1 : v (f 1) (f 1) ≠ 0 := by
    intro hz
    apply (edgeData _ _ h01).2
    rw [z10, hz]
    grind
  have d0 : v (f 0) (f 0) ≠ 0 := by
    intro hz
    apply (edgeData _ _ h01).2
    rw [z10, hz]
    grind
  have d2 : v (f 2) (f 2) ≠ 0 := transfer h12 z12
  have d3 : v (f 3) (f 3) ≠ 0 := by
    rcases hlast with h13 | h23
    · exact transfer h13 ((support _ _ h01 _ (fne (by decide)) (fne (by decide))).2)
    · exact transfer h23 ((support _ _ h12 _ (fne (by decide)) (fne (by decide))).2)
  refine ⟨?_, support⟩
  intro i
  obtain ⟨k, rfl⟩ := surj i
  rcases treeDiagonalIndices k with rfl | rfl | rfl | rfl
  · exact d0
  · exact d1
  · exact d2
  · exact d3

#print axioms treeDiagonal

end GramObstructions.C42
