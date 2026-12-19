-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Relabel

namespace GramObstructions.C42

open Std Lean.Grind

private def pairIndex (i j : I) : J :=
  if i = 0 then
    if j = 1 then 0 else if j = 2 then 1 else 2
  else if i = 1 then
    if j = 2 then 3 else 4
  else 5

private theorem pairIndex_endpoints : ∀ e : J, pairIndex (lo e) (hi e) = e := by
  decide

private theorem ordered_endpoints : ∀ e : J, lo e < hi e := by
  decide

private theorem reversed_endpoints : ∀ e : J, ¬ hi e < lo e := by
  decide

private theorem pair_cases : ∀ i j : I, i ≠ j →
    ∃ e : J, (i = lo e ∧ j = hi e) ∨ (i = hi e ∧ j = lo e) := by
  decide

private theorem same_endpoints (e f : J) :
    (lo e = lo f ∧ hi e = hi f) ↔ e = f := by
  constructor
  · intro h
    calc
      e = pairIndex (lo e) (hi e) := (pairIndex_endpoints e).symm
      _ = pairIndex (lo f) (hi f) := by rw [h.1, h.2]
      _ = f := pairIndex_endpoints f
  · intro h
    cases h
    exact ⟨rfl, rfl⟩

private theorem same_endpoints_rev (e f : J) :
    (hi e = hi f ∧ lo e = lo f) ↔ e = f :=
  ⟨fun h => (same_endpoints e f).mp ⟨h.2, h.1⟩,
    fun h => let h' := (same_endpoints e f).mpr h; ⟨h'.2, h'.1⟩⟩

private theorem crossed_endpoints : ∀ e f : J, ¬ (lo e = hi f ∧ hi e = lo f) := by
  decide

private theorem crossed_endpoints_rev (e f : J) : ¬ (hi e = lo f ∧ lo e = hi f) :=
  fun h => crossed_endpoints e f ⟨h.2, h.1⟩

theorem orient {F : Type u} [Field F] (ns : ∀ x : F, x*x ≠ -1)
    (v : Mat F 4 4) (a : J → F) (D : I → J → F) (good : J → Prop)
    (axis : ∀ e, good e → OnAxis (wedge (v (lo e)) (v (hi e))) e)
    (cut : ∀ z : I → F, (∀ e, good e → z (lo e) = z (hi e)) → ∀ i j, z i = z j)
    (nz : ∀ e, a e ≠ 0)
    (eq : ∀ e j, a e * (D (lo e) j - D (hi e) j) =
      (a e)^2 * (if e=j then 1 else 0) + wedge (v (lo e)) (v (hi e)) j) : False := by
  let A : Mat F 4 4 := fun i j =>
    if i < j then a (pairIndex i j) else a (pairIndex j i)
  let B : I → I → I → F := fun i p q =>
    if p < q then D i (pairIndex p q) else
      if q < p then -D i (pairIndex q p) else 0
  apply relabel ns v A B good axis cut
  · intro i j hij
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := pair_cases i j hij <;>
      simpa only [A, ordered_endpoints, reversed_endpoints, ite_true, ite_false,
        pairIndex_endpoints] using nz e
  · intro i j p q hij hpq
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := pair_cases i j hij <;>
      obtain ⟨f, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := pair_cases p q hpq
    all_goals
      simp only [A, B, ordered_endpoints, reversed_endpoints, ite_true, ite_false,
        pairIndex_endpoints, same_endpoints, same_endpoints_rev,
        crossed_endpoints, crossed_endpoints_rev]
      have h := eq e f
      simp only [wedge] at h
    · grind
    · have hneg := congrArg (fun x : F => -x) h
      grind
    · have hneg := congrArg (fun x : F => -x) h
      grind
    · grind

#print axioms orient

end GramObstructions.C42
