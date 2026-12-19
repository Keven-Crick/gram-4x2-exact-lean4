-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Potentials
import GramObstructions.DiagonalRelation
import GramObstructions.WedgePair

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem differenceLaw {F : Type u} [Field F] (X : SatFrame F)
    (L R : Mat F 4 4) (f : J → T) (n : I → F) (s : J → F)
    (ns : ∀ e, s e ≠ 0)
    (hn : ∀ e i, n i * mul (mul L (off X.W (f e))) R i i =
      s e * ((if i = lo e then 1 else 0) - (if i = hi e then 1 else 0))) :
    ∃ d : I → J → F, ∀ e j,
      act (c2 L) (block X.W 0 · (f e)) j - act (c2 L) (block X.W 1 · (f e)) j =
        s e * (d (lo e) j - d (hi e) j) := by
  have coords (i : I) : ∃ z : Fin 3 → F, ∀ e,
      finSum 3 (fun k => X.U (f e) k * z k) =
        s e * ((if i = lo e then 1 else 0) - (if i = hi e then 1 else 0)) := by
    obtain ⟨z, hz⟩ := diagParam X L R i
    refine ⟨fun k => z k * n i, fun e => ?_⟩
    rw [← hn e i, hz (f e), ← finSum_mul_left]
    exact finSum_congr (fun k => by grind)

  let delta (j : J) (t : T) : F :=
    act (c2 L) (block X.W 0 · t) j - act (c2 L) (block X.W 1 · t) j
  have contracted (a : Fin 2) (k l : J) :
      finSum 9 (fun t => coeff X.W t l * block X.W a k t) = eye F 6 k l := by
    calc
      _ = mul (block X.W a) (coeff X.W) k l :=
        finSum_congr (fun t => by grind)
      _ = eye F 6 k l := by rw [diagonal X.W X.unit a]

  have parameters (j : J) : ∃ y : Fin 3 → F, ∀ t,
      delta j t = finSum 3 (fun k => X.U t k * y k) := by
    apply X.parametrizes
    intro l
    have expand (t : T) :
        coeff X.W t l * delta j t = finSum 6 (fun k =>
          c2 L j k * (coeff X.W t l * block X.W 0 k t -
            coeff X.W t l * block X.W 1 k t)) := by
      unfold delta act
      rw [← finSum_sub, ← finSum_mul_left]
      exact finSum_congr (fun k => by grind)
    rw [finSum_congr expand, finSum_comm 9 6]
    refine (finSum_congr (g := fun _ => 0) ?_).trans (finSum_zero 6)
    intro k
    rw [finSum_mul_left, finSum_sub, contracted 0 k l, contracted 1 k l]
    grind

  have witnesses (j : J) : ∃ p : I → F, ∀ e,
      delta j (f e) = s e * (p (lo e) - p (hi e)) := by
    obtain ⟨y, hy⟩ := parameters j
    obtain ⟨p, hp⟩ := potentials X.U f s ns coords y
    exact ⟨p, fun e => (hy (f e)).trans (hp e)⟩
  exact ⟨fun i j => Classical.choose (witnesses j) i,
    fun e j => Classical.choose_spec (witnesses j) e⟩

#print axioms differenceLaw

end GramObstructions.C42
