-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Scheme

namespace GramObstructions.C42

open Std Lean.Grind

section

variable {F : Type u} [Field F]

private theorem cancelLeft {x y : F} (hx : x ≠ 0) (h : x * y = 0) : y = 0 := by
  have hc := congrArg (fun z => x⁻¹ * z) h
  change x⁻¹ * (x * y) = x⁻¹ * 0 at hc
  rwa [← Semiring.mul_assoc, Field.inv_mul_cancel hx, Semiring.one_mul, Semiring.mul_zero] at hc

private def quad (a b c x : F) : F := a + x * b + x * x * c

private theorem rootPair {a b c x y : F} (hxy : x ≠ y)
    (hx : quad a b c x = 0) (hy : quad a b c y = 0) : b + (y + x) * c = 0 := by
  have hn : y - x ≠ 0 := by grind
  apply cancelLeft hn
  calc
    (y - x) * (b + (y + x) * c) = quad a b c y - quad a b c x := by
      unfold quad
      grind
    _ = 0 := by rw [hy, hx]; grind

private theorem threeRoots {a b c x y z : F}
    (hxy : x ≠ y) (hxz : x ≠ z) (hzy : z ≠ y)
    (hx : quad a b c x = 0) (hy : quad a b c y = 0) (hz : quad a b c z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hn : z - y ≠ 0 := by grind
  have h₁ := rootPair hxy hx hy
  have h₂ := rootPair hxz hx hz
  have hc : c = 0 := by
    apply cancelLeft hn
    calc
      (z - y) * c = (b + (z + x) * c) - (b + (y + x) * c) := by grind
      _ = 0 := by rw [h₂, h₁]; grind
  have hb : b = 0 := by grind
  have ha : a = 0 := by
    dsimp only [quad] at hx
    grind
  exact ⟨ha, hb, hc⟩

/-- At most two points need to be excluded for a nonzero quadratic. -/
private theorem quadAvoid (a b c : F) (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    ∃ roots : List F, ∀ x, x ∉ roots → quad a b c x ≠ 0 := by
  classical
  by_cases h : ∃ x, quad a b c x = 0
  · obtain ⟨x, hx⟩ := h
    by_cases h' : ∃ y, y ≠ x ∧ quad a b c y = 0
    · obtain ⟨y, hyx, hy⟩ := h'
      refine ⟨[x, y], fun z hz hzRoot => hn ?_⟩
      have hzx : z ≠ x := fun he => hz (he.symm ▸ List.Mem.head [y])
      have hzy : z ≠ y := fun he => hz (he.symm ▸ List.Mem.tail x (List.Mem.head []))
      exact threeRoots (fun he => hyx he.symm) (fun he => hzx he.symm) hzy hx hy hzRoot
    · refine ⟨[x], fun z hz hzRoot => h' ⟨z, ?_, hzRoot⟩⟩
      exact fun he => hz (he.symm ▸ List.Mem.head [])
  · exact ⟨[], fun x _ hx => h ⟨x, hx⟩⟩

omit [Field F] in
private theorem combineAvoid {P Q : F → Prop} {A B : List F}
    (hA : ∀ x, x ∉ A → P x) (hB : ∀ x, x ∉ B → Q x) :
    ∀ x, x ∉ A ++ B → P x ∧ Q x := by
  intro x hx
  exact ⟨hA x (fun h => hx (List.mem_append.mpr (Or.inl h))),
    hB x (fun h => hx (List.mem_append.mpr (Or.inr h)))⟩

omit [Field F] in
private theorem commonAvoid (n : Nat) (P : Fin n → F → Prop)
    (h : ∀ i, ∃ roots : List F, ∀ x, x ∉ roots → P i x) :
    ∃ roots : List F, ∀ x, x ∉ roots → ∀ i, P i x := by
  induction n with
  | zero => exact ⟨[], fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨A, hA⟩ := h 0
    obtain ⟨B, hB⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    refine ⟨A ++ B, fun x hx i => ?_⟩
    obtain ⟨h0, hs⟩ := combineAvoid hA hB x hx
    exact Fin.cases (motive := fun i => P i x) h0 hs i

private def wedge (u v : Fin 4 → Fin 2 → F)
    (i j : Fin 4) (c d : Fin 2) : F :=
  u i c * v j d - v i c * u j d

private def lin (a b : F) (u : Fin 4 → Fin 2 → F) (i : Fin 4) : F :=
  a * u i 0 + b * u i 1

private theorem expandWedge (u v : Fin 4 → Fin 2 → F) (i j : Fin 4)
    (a b c d : F) :
    lin a b u i * lin c d v j - lin a b v i * lin c d u j =
      (a * c) * wedge u v i j 0 0 + (a * d) * wedge u v i j 0 1 +
      (b * c) * wedge u v i j 1 0 + (b * d) * wedge u v i j 1 1 := by
  unfold lin wedge
  grind

private theorem mixedWedges (u v : Fin 4 → Fin 2 → F) :
    ∃ roots : List F, ∀ x, x ∉ roots →
      ((∃ i j, lin 1 x u i * lin 1 x v j - lin 1 x v i * lin 1 x u j ≠ 0) ↔
       (∃ i j, lin (-x) 1 u i * lin (-x) 1 v j -
          lin (-x) 1 v i * lin (-x) 1 u j ≠ 0)) := by
  classical
  let a := fun i j => wedge u v i j 0 0
  let b := fun i j => wedge u v i j 0 1 + wedge u v i j 1 0
  let c := fun i j => wedge u v i j 1 1
  have left (i j : Fin 4) (x : F) :
      lin 1 x u i * lin 1 x v j - lin 1 x v i * lin 1 x u j =
        quad (a i j) (b i j) (c i j) x := by
    rw [expandWedge]
    dsimp only [quad, a, b, c]
    grind
  have right (i j : Fin 4) (x : F) :
      lin (-x) 1 u i * lin (-x) 1 v j - lin (-x) 1 v i * lin (-x) 1 u j =
        quad (c i j) (-(b i j)) (a i j) x := by
    rw [expandWedge]
    dsimp only [quad, a, b, c]
    grind
  by_cases h : ∃ i j, ¬ (a i j = 0 ∧ b i j = 0 ∧ c i j = 0)
  · obtain ⟨i, j, hn⟩ := h
    have hn' : ¬ (c i j = 0 ∧ -(b i j) = 0 ∧ a i j = 0) := by
      rintro ⟨hc, hb, ha⟩
      exact hn ⟨ha, by grind, hc⟩
    obtain ⟨A, hA⟩ := quadAvoid _ _ _ hn
    obtain ⟨B, hB⟩ := quadAvoid _ _ _ hn'
    refine ⟨A ++ B, fun x hx => ?_⟩
    obtain ⟨hLeft, hRight⟩ := combineAvoid hA hB x hx
    exact ⟨fun _ => ⟨i, j, by rw [right]; exact hRight⟩,
      fun _ => ⟨i, j, by rw [left]; exact hLeft⟩⟩
  · have zeros (i j : Fin 4) : a i j = 0 ∧ b i j = 0 ∧ c i j = 0 := by
      apply Classical.byContradiction
      exact fun hn => h ⟨i, j, hn⟩
    refine ⟨[], fun x _ => ⟨?_, ?_⟩⟩
    · rintro ⟨i, j, hn⟩
      rw [left] at hn
      obtain ⟨ha, hb, hc⟩ := zeros i j
      exact False.elim (hn (by rw [quad, ha, hb, hc]; grind))
    · rintro ⟨i, j, hn⟩
      rw [right] at hn
      obtain ⟨ha, hb, hc⟩ := zeros i j
      exact False.elim (hn (by rw [quad, ha, hb, hc]; grind))

private def rowA (x : F) (c : Fin 2) : F := if c = 0 then 1 else -x
private def rowB (x : F) (c : Fin 2) : F := if c = 0 then x else 1

private theorem rowDot (x : F) (c d : Fin 2) :
    rowA x c * rowA x d + rowB x c * rowB x d =
      if c = d then 1 + x * x else 0 := by
  have cases2 (i : Fin 2) : i = 0 ∨ i = 1 := by
    have hi := i.isLt
    have hv : i.val = 0 ∨ i.val = 1 := by omega
    exact hv.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
  rcases cases2 c with rfl | rfl <;> rcases cases2 d with rfl | rfl <;>
    simp [rowA, rowB] <;> grind

/-- One scalar column mixing synchronizes the nonvanishing of the two diagonal
wedges in every term. Rescaling the output coefficients preserves unit weights. -/
theorem mix (avoid : ∀ l : List F, ∃ x : F, x ∉ l)
    (ns : ∀ x : F, x * x ≠ -1) (W : WeightedSkewDecomp F 4 2 9) (unit : ∀ i, W.d i = 1) :
    ∃ V : WeightedSkewDecomp F 4 2 9, (∀ i, V.d i = 1) ∧
      ∀ t, ((∃ i j, V.u t i 0 * V.v t j 0 - V.v t i 0 * V.u t j 0 ≠ 0) ↔
            (∃ i j, V.u t i 1 * V.v t j 1 - V.v t i 1 * V.u t j 1 ≠ 0)) := by
  let P (t : Fin 9) (x : F) :=
    ((∃ i j, lin 1 x (W.u t) i * lin 1 x (W.v t) j -
        lin 1 x (W.v t) i * lin 1 x (W.u t) j ≠ 0) ↔
     (∃ i j, lin (-x) 1 (W.u t) i * lin (-x) 1 (W.v t) j -
        lin (-x) 1 (W.v t) i * lin (-x) 1 (W.u t) j ≠ 0))
  obtain ⟨roots, hRoots⟩ := commonAvoid 9 P (fun t => mixedWedges (W.u t) (W.v t))
  obtain ⟨x, hx⟩ := avoid roots
  let k := 1 + x * x
  have hk : k ≠ 0 := by
    change 1 + x * x ≠ 0
    intro hz
    apply ns x
    grind
  let U := fun t i c => lin (rowA x c) (rowB x c) (W.u t) i
  let V := fun t i c => lin (rowA x c) (rowB x c) (W.v t) i
  let W' : WeightedSkewDecomp F 4 2 9 := {
    d := fun _ => 1
    C := fun t r s => k⁻¹ * W.C t r s
    u := U
    v := V
    skew_diag := fun t r => by rw [W.skew_diag, Semiring.mul_zero]
    skew_symm := fun t r s => by rw [W.skew_symm]; grind
    decomp := by
      intro r s i j c d
      let S : F := skewBasis r s i j
      let a := rowA x c
      let b := rowB x c
      let e := rowA x d
      let f := rowB x d
      let H := fun p q t => W.C t r s * wedge (W.u t) (W.v t) i j p q
      have original (p q : Fin 2) :
          finSum 9 (H p q) = S * (if p = q then 1 else 0) := by
        simpa only [H, wedge, S, unit] using W.decomp r s i j p q
      have hne : (0 : Fin 2) ≠ 1 := by decide
      have hne' : (1 : Fin 2) ≠ 0 := by decide
      have h00 : finSum 9 (H 0 0) = S := by
        have h := original 0 0
        rwa [ite_eq_left rfl, Semiring.mul_one] at h
      have h01 : finSum 9 (H 0 1) = 0 := by
        have h := original 0 1
        rwa [ite_eq_right hne, Semiring.mul_zero] at h
      have h10 : finSum 9 (H 1 0) = 0 := by
        have h := original 1 0
        rwa [ite_eq_right hne', Semiring.mul_zero] at h
      have h11 : finSum 9 (H 1 1) = S := by
        have h := original 1 1
        rwa [ite_eq_left rfl, Semiring.mul_one] at h
      have point (t : Fin 9) :
          (k⁻¹ * W.C t r s) * (U t i c * V t j d - V t i c * U t j d) =
            k⁻¹ * ((a * e) * H 0 0 t + (a * f) * H 0 1 t +
              (b * e) * H 1 0 t + (b * f) * H 1 1 t) := by
        change (k⁻¹ * W.C t r s) *
          (lin a b (W.u t) i * lin e f (W.v t) j -
           lin a b (W.v t) i * lin e f (W.u t) j) = _
        rw [expandWedge]
        dsimp only [H]
        grind
      have dot : a * e + b * f = if c = d then k else 0 := rowDot x c d
      have inv : k⁻¹ * k = 1 := Field.inv_mul_cancel hk
      calc
        _ = finSum 9 (fun t => k⁻¹ * ((a * e) * H 0 0 t + (a * f) * H 0 1 t +
                (b * e) * H 1 0 t + (b * f) * H 1 1 t)) := finSum_congr point
        _ = k⁻¹ * ((a * e + b * f) * S) := by
          simp only [finSum_add, finSum_mul_left, h00, h01, h10, h11]
          grind
        _ = skewBasis r s i j * (if c = d then 1 else 0) := by
          change _ = S * (if c = d then 1 else 0)
          rw [dot]
          by_cases h : c = d
          · simp only [h, ↓reduceIte]
            rw [← Semiring.mul_assoc, inv]
            grind
          · simp only [h, ↓reduceIte]
            grind
  }
  refine ⟨W', fun _ => rfl, fun t => ?_⟩
  have ht := hRoots x hx t
  change P t x at ht
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simpa only [W', U, V, rowA, rowB, ite_true, ite_eq_right hne, P] using ht

#print axioms mix

end

end GramObstructions.C42
