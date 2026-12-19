import GramObstructions.Compound

namespace GramObstructions.C42
open Std Lean.Grind

def Adj (good : J → Prop) (i j : I) : Prop :=
  ∃ e, good e ∧ ((lo e = i ∧ hi e = j) ∨ (lo e = j ∧ hi e = i))

private abbrev selected (b₀ b₁ b₂ b₃ b₄ b₅ : Fin 2) (e : J) : Prop :=
  (if e = 0 then b₀ else if e = 1 then b₁ else if e = 2 then b₂
   else if e = 3 then b₃ else if e = 4 then b₄ else b₅) = 1

private instance (b₀ b₁ b₂ b₃ b₄ b₅ : Fin 2) (i j : I) :
    Decidable (Adj (selected b₀ b₁ b₂ b₃ b₄ b₅) i j) := by
  unfold Adj
  infer_instance

private def side (mask : Fin 16) (i : I) : Bool :=
  mask.val.testBit i.val

private def treeOrder (a b c d : I) (i : I) : I :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

-- Enumerate the 64 edge sets and all 16 vertex subsets. For each connected
-- edge set, look for an ordered two-edge path and a third edge to its
-- remaining vertex. The adjacency tests precede the permutation tests.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem finiteTree :
    ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Fin 2,
      (∀ mask : Fin 16,
        (∀ e : J, selected b₀ b₁ b₂ b₃ b₄ b₅ e →
          side mask (lo e) = side mask (hi e)) →
        ∀ i : I, side mask i = side mask 0) →
      ∃ a b c d : I,
        Adj (selected b₀ b₁ b₂ b₃ b₄ b₅) (treeOrder a b c d 0) (treeOrder a b c d 1) ∧
        Adj (selected b₀ b₁ b₂ b₃ b₄ b₅) (treeOrder a b c d 1) (treeOrder a b c d 2) ∧
        (Adj (selected b₀ b₁ b₂ b₃ b₄ b₅) (treeOrder a b c d 1) (treeOrder a b c d 3) ∨
         Adj (selected b₀ b₁ b₂ b₃ b₄ b₅) (treeOrder a b c d 2) (treeOrder a b c d 3)) ∧
        (∀ i j : I, treeOrder a b c d i = treeOrder a b c d j → i = j) ∧
        (∀ j : I, ∃ i : I, treeOrder a b c d i = j) := by
  decide

private theorem edgeCases :
    ∀ e : J, e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by
  decide

theorem treeCut {F : Type u} [Field F] (good : J → Prop)
    (cut : ∀ v : I → F, (∀ e, good e → v (lo e) = v (hi e)) → ∀ i j, v i = v j) :
    ∃ f : I → I, (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j) ∧
      Adj good (f 0) (f 1) ∧ Adj good (f 1) (f 2) ∧
      (Adj good (f 1) (f 3) ∨ Adj good (f 2) (f 3)) := by
  classical
  let bit (e : J) : Fin 2 := if good e then 1 else 0
  have decode (e : J) : bit e = 1 ↔ good e := by
    by_cases h : good e <;> simp [bit, h]
  let maskGood := selected (bit 0) (bit 1) (bit 2) (bit 3) (bit 4) (bit 5)
  have same (e : J) : maskGood e ↔ good e := by
    rcases edgeCases e with h | h | h | h | h | h <;> subst e <;>
      first | exact decode 0 | exact decode 1 | exact decode 2
            | exact decode 3 | exact decode 4 | exact decode 5
  have constant (mask : Fin 16)
      (h : ∀ e : J, maskGood e → side mask (lo e) = side mask (hi e))
      (i : I) : side mask i = side mask 0 := by
    let v (j : I) : F := if side mask j = true then 1 else 0
    have hv := cut v (by
      intro e he
      dsimp only [v]
      rw [h e ((same e).2 he)]) i 0
    have h01 : (0 : F) ≠ 1 := Field.zero_ne_one
    cases hi : side mask i <;> cases hzero : side mask 0 <;>
      simp [v, hi, hzero, h01, Ne.symm h01] at hv ⊢
  obtain ⟨a, b, c, d, hab, hbc, hlast, hinj, hsurj⟩ :=
    finiteTree (bit 0) (bit 1) (bit 2) (bit 3) (bit 4) (bit 5) constant
  have liftAdj {i j : I} (h : Adj maskGood i j) : Adj good i j := by
    obtain ⟨e, he, endpoints⟩ := h
    exact ⟨e, (same e).1 he, endpoints⟩
  exact ⟨treeOrder a b c d, hinj, hsurj, liftAdj hab, liftAdj hbc,
    Or.elim hlast (fun h => Or.inl (liftAdj h)) (fun h => Or.inr (liftAdj h))⟩

end GramObstructions.C42
