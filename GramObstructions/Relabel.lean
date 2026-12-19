-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.TreeDiagonal
import GramObstructions.SignObstruction

namespace GramObstructions.C42

open Std Lean.Grind

private def swap01 (i : I) : I :=
  if i = 0 then 1 else if i = 1 then 0 else i

private theorem swap01_injective : ∀ i j : I, swap01 i = swap01 j → i = j := by
  decide

theorem relabel {F : Type u} [Field F] (ns : ∀ x : F, x*x ≠ -1)
    (v a : Mat F 4 4) (D : I → I → I → F) (good : J → Prop)
    (axis : ∀ e, good e → OnAxis (wedge (v (lo e)) (v (hi e))) e)
    (cut : ∀ z : I → F, (∀ e, good e → z (lo e) = z (hi e)) → ∀ i j, z i = z j)
    (nz : ∀ i j, i ≠ j → a i j ≠ 0)
    (eq : ∀ i j p q, i ≠ j → p ≠ q →
      a i j * (D i p q - D j p q) =
        (a i j)^2 * ((if i=p ∧ j=q then 1 else 0) - (if i=q ∧ j=p then 1 else 0)) +
          (v i p*v j q - v i q*v j p)) : False := by
  obtain ⟨diag, support⟩ := treeDiagonal v good axis cut
  obtain ⟨f, inj, _, h01, h12, last⟩ := treeCut good cut
  let frame (g : I → I) (injective : ∀ i j, g i = g j → i = j) : EdgeFrame F :=
    { f := fun i p => v (g i) (g p)
      a := fun i j => a (g i) (g j)
      D := fun i p q => D (g i) (g p) (g q)
      diag_ne_zero := fun i => diag (g i)
      a_ne_zero := fun i j hij => nz (g i) (g j) (fun h => (by omega : i ≠ j) (injective i j h))
      equation := by
        intro i j p q hij hpq
        have h := eq (g i) (g j) (g p) (g q)
          (fun h => (by omega : i ≠ j) (injective i j h))
          (fun h => (by omega : p ≠ q) (injective p q h))
        have same : (g i = g p ∧ g j = g q) ↔ (i = p ∧ j = q) :=
          ⟨fun h => ⟨injective i p h.1, injective j q h.2⟩,
            fun h => ⟨congrArg g h.1, congrArg g h.2⟩⟩
        have reversed : ¬ (g i = g q ∧ g j = g p) := by
          intro h
          have hi := injective i q h.1
          have hj := injective j p h.2
          rw [hi, hj] at hij
          omega
        simp only [same, ite_eq_right reversed] at h
        grind }
  have repeated (g : I → I) (injective : ∀ i j, g i = g j → i = j) (i j : I)
      (edge : Adj good (g i) (g j)) : Repeated (frame g injective) i j := by
    intro p hpi hpj
    exact support (g i) (g j) edge (g p)
      (fun h => hpi (injective p i h)) (fun h => hpj (injective p j h))
  rcases last with h13 | h23
  · let g (i : I) : I := f (swap01 i)
    have gInj (i j : I) (h : g i = g j) : i = j :=
      swap01_injective i j (inj (swap01 i) (swap01 j) h)
    have h10 : Adj good (f 1) (f 0) := by
      obtain ⟨e, he, ends⟩ := h01
      exact ⟨e, he, ends.elim Or.inr Or.inl⟩
    exact noStar (frame g gInj) ns
      (repeated g gInj 0 1 h10) (repeated g gInj 0 2 h12) (repeated g gInj 0 3 h13)
  · exact noPath (frame f inj) ns
      (repeated f inj 0 1 h01) (repeated f inj 1 2 h12) (repeated f inj 2 3 h23)

#print axioms relabel

end GramObstructions.C42
