-- Copyright (c) 2026 Keven Crick. SPDX-License-Identifier: Apache-2.0
-- Integer transcription of Keven Crick's Gram42.Table.ten, with all outputs.
import GramObstructions.CompoundExact

namespace GramObstructions.C42

open Std Lean.Grind

private def edge (i : Nat) : Fin 4 × Fin 4 :=
  ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] :
    List (Fin 4 × Fin 4))[i]?.getD (0, 0)

private def a (i r : Fin 4) (c : Fin 2) : Int :=
  if i = r ∧ c = 0 then 1 else 0

private def b (i r : Fin 4) (c : Fin 2) : Int :=
  if i = r ∧ c = 1 then 1 else 0

private def leftForm (t : Fin 10) (r : Fin 4) (c : Fin 2) : Int :=
  if h : t.val < 4 then a ⟨t.val, h⟩ r c
  else
    let (i, j) := edge (t.val - 4)
    a i r c + b j r c

private def rightForm (t : Fin 10) (r : Fin 4) (c : Fin 2) : Int :=
  if h : t.val < 4 then b ⟨t.val, h⟩ r c
  else
    let (i, j) := edge (t.val - 4)
    a j r c - b i r c

private def squareForm (t : Fin 14) (r : Fin 4) (c : Fin 2) : Int :=
  if h : t.val < 4 then a ⟨t.val, h⟩ r c
  else if h₈ : t.val < 8 then b ⟨t.val - 4, by omega⟩ r c
  else
    let (i, j) := edge (t.val - 8)
    b i r c + b j r c

private def forwardUpper (t : Fin 10) (r s : Fin 4) : Int :=
  if t.val < 4 then (if t.val = r.val then 1 else 0)
  else if edge (t.val - 4) = (r, s) then 1 else 0

private def reverseUpper (t : Fin 10) (s : Fin 4) : Int :=
  if t.val < 4 ∧ t.val = s.val then -1 else 0

private def forward (t : Fin 10) (r s : Fin 4) : Int :=
  if r.val < s.val then forwardUpper t r s
  else if s.val < r.val then reverseUpper t r else 0

private def reverse (t : Fin 10) (r s : Fin 4) : Int :=
  forward t s r

private def squareWeight (t : Fin 14) (r s : Fin 4) : Int :=
  if r = s then
    if t.val = r.val ∨ t.val = 4 + r.val then 1 else 0
  else if t.val < 4 then 0
  else if t.val < 8 then
    if t.val - 4 = r.val ∨ t.val - 4 = s.val then -1 else 0
  else if edge (t.val - 8) = (r, s) ∨ edge (t.val - 8) = (s, r) then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem tableValid :
    checkIntGramValid 4 2 10 14 1 leftForm rightForm squareForm forward reverse
      squareWeight = true := by
  decide +kernel

/-- Keven Crick's fourteen-square table in the all-output coefficient model. -/
def scheme42With14 : GramScheme Int 4 2 10 14 where
  u := leftForm
  v := rightForm
  w := squareForm
  f := forward
  fRev := reverse
  hSq := squareWeight
  valid := checkIntGramValid_sound tableValid

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem scheme42With14_ternary : IsTernaryScheme scheme42With14 :=
  checkTernaryScheme_sound (by decide +kernel)

theorem exactNoRootWith14 {F : Type u} [Field F]
    (avoid : ∀ l : List F, ∃ x : F, x ∉ l) (ns : ∀ x : F, x * x ≠ -1) :
    Nonempty (GramScheme F 4 2 10 14) ∧ ∀ g q, GramScheme F 4 2 g q → 10 ≤ g :=
  ⟨⟨scheme42With14.ofInt⟩, (exactNoRoot avoid ns).2⟩

theorem exactOrderedWith14 {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F]
    [IsLinearOrder F] [OrderedRing F] :
    Nonempty (GramScheme F 4 2 10 14) ∧ ∀ g q, GramScheme F 4 2 g q → 10 ≤ g :=
  ⟨⟨scheme42With14.ofInt⟩, (exactOrdered (F := F)).2⟩

end GramObstructions.C42
