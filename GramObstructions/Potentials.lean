-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Compound

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem potentials {F : Type u} [Field F] (U : Mat F 9 3) (f : J → T)
    (s : J → F) (ns : ∀ e, s e ≠ 0)
    (coords : ∀ i : I, ∃ z : Fin 3 → F, ∀ e,
      finSum 3 (fun k => U (f e) k * z k) =
        s e * ((if i = lo e then 1 else 0) - (if i = hi e then 1 else 0)))
    (y : Fin 3 → F) :
    ∃ d : I → F, ∀ e,
      finSum 3 (fun k => U (f e) k * y k) = s e * (d (lo e) - d (hi e)) := by
  let edge : Fin 3 → J := fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  let vertex : Fin 3 → I := fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  let indicator : I → Fin 3 → F := fun v j => if vertex j = v then 1 else 0
  let R : Mat F 6 3 := fun e k => U (f e) k
  let Z : Mat F 3 3 := fun k j => Classical.choose (coords (vertex j)) k
  have hZ (e : J) (j : Fin 3) :
      mul R Z e j = s e * (indicator (lo e) j - indicator (hi e) j) :=
    Classical.choose_spec (coords (vertex j)) e
  have hlo : ∀ i j : Fin 3, vertex j ≠ lo (edge i) := by
    dsimp only [vertex, edge]
    decide
  have hhi : ∀ i j : Fin 3, vertex j = hi (edge i) ↔ i = j := by
    dsimp only [vertex, edge]
    decide

  -- On edges 01, 02 and 03, the chosen columns give a diagonal matrix.
  let A : Mat F 3 3 := fun i k => (-s (edge i))⁻¹ * R (edge i) k
  have hAZ : mul A Z = eye F 3 := by
    funext i j
    have hc : -s (edge i) ≠ 0 := by
      have hn := ns (edge i)
      grind
    calc
      mul A Z i j = (-s (edge i))⁻¹ * mul R Z (edge i) j := by
        change finSum 3 (fun k => ((-s (edge i))⁻¹ * R (edge i) k) * Z k j) =
          (-s (edge i))⁻¹ * finSum 3 (fun k => R (edge i) k * Z k j)
        rw [← finSum_mul_left]
        exact finSum_congr (fun k => Semiring.mul_assoc _ _ _)
      _ = eye F 3 i j := by
        rw [hZ]
        by_cases hij : i = j
        · subst hij
          simp only [indicator, hlo, hhi, ite_false, ite_true, eye]
          have he : s (edge i) * (0 - 1) = -s (edge i) := by grind
          rw [he, Field.inv_mul_cancel hc]
        · simp only [indicator, hlo, hhi, hij, ite_false, eye]
          grind

  let Y : Mat F 3 1 := fun k _ => y k
  let C : Mat F 3 1 := mul A Y
  have hY : Y = mul Z C := by
    change Y = mul Z (mul A Y)
    rw [← mul_assoc, flipInv hAZ, eye_mul]
  let d : I → F := fun v => finSum 3 (fun j => indicator v j * C j 0)
  refine ⟨d, fun e => ?_⟩
  change mul R Y e 0 = s e * (d (lo e) - d (hi e))
  calc
    mul R Y e 0 = mul (mul R Z) C e 0 := by
      rw [mul_assoc, ← hY]
    _ = s e * (d (lo e) - d (hi e)) := by
      change finSum 3 (fun j => mul R Z e j * C j 0) = _
      unfold d
      rw [← finSum_sub, ← finSum_mul_left]
      exact finSum_congr (fun j => by rw [hZ]; grind)

end GramObstructions.C42
