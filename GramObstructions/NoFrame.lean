-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Orient
import GramObstructions.ConnectedSupport
import GramObstructions.DifferenceLaw

namespace GramObstructions.C42

open Std Lean.Grind

universe u

theorem noFrame {F : Type u} [Field F] (g : Ground F) (X : SatFrame F) : False := by
  classical
  obtain ⟨L, E, R, B, f, hLE, hBR, _, sur, axis, diag⟩ := simultaneous g X
  obtain ⟨n, s, hn, hs, pos⟩ := edgeNormal X L R B f hBR axis diag
  have cut := connectedSupport X L E R B f hLE hBR sur axis diag n hn s hs pos
  let selected (e : J) : T := X.f (f e)
  obtain ⟨D, hdiff⟩ := differenceLaw X L R selected n s hs pos
  let P (e j : J) : F := act (c2 L) (block X.W 0 · (selected e)) j
  let Q (e j : J) : F := act (c2 L) (block X.W 1 · (selected e)) j
  let good (e : J) : Prop := ∀ j, j ≠ e → Q e j = 0
  let a (e : J) : F := P e e / s e
  let v : Mat F 4 4 := fun i p => (n i)⁻¹ * mul L (fun k j => B j k) p i
  have pAxis (e : J) : OnAxis (P e) e := axis e
  have scaled (e : J) : a e * s e = P e e := by
    have h := hs e
    dsimp [a]
    grind
  have aNZ (e : J) : a e ≠ 0 := by
    intro hz
    have h := scaled e
    rw [hz, Semiring.zero_mul] at h
    exact (pAxis e).1 h.symm
  have cancelRight {x y z : F} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
    have h' := congrArg (· * z⁻¹) h
    simpa only [Semiring.mul_assoc, Field.mul_inv_cancel hz, Semiring.mul_one] using h'
  have squareNZ (e : J) : s e * s e ≠ 0 := by
    intro hz
    exact hs e (cancelRight (hs e) (hz.trans (Semiring.zero_mul _).symm))
  have product (e j : J) :
      P e e * Q e j = -(s e * s e) * wedge (v (lo e)) (v (hi e)) j :=
    edgeProduct X L R B hBR n hn (selected e) e (s e) (diag (selected e)) (pos e) j
  have qPivot (e : J) (he : good e) : Q e e ≠ 0 := by
    intro hz
    have qZero : Q e = fun _ => 0 := by
      funext j
      by_cases hj : j = e
      · subst j
        exact hz
      · exact he j hj
    have undo : act (c2 E) (Q e) = (block X.W 1 · (selected e)) :=
      undo6 E L (flipInv hLE) (block X.W 1 · (selected e))
    rw [qZero] at undo
    have rawZero (j : J) : block X.W 1 j (X.f (f e)) = 0 := by
      have h := (congrFun undo j).symm
      simpa only [act, Semiring.mul_zero, finSum_zero] using h
    have h := congrFun (congrFun X.leftQ (f e)) (f e)
    simp only [mul, rawZero, Semiring.mul_zero, finSum_zero, eye] at h
    exact (Field.zero_ne_one : (0 : F) ≠ 1) h
  have wedgeAxis (e : J) (he : good e) :
      OnAxis (wedge (v (lo e)) (v (hi e))) e := by
    constructor
    · intro hz
      have h := product e e
      rw [hz, Semiring.mul_zero] at h
      exact (pAxis e).1 (cancelRight (qPivot e he) (h.trans (Semiring.zero_mul _).symm))
    · intro j hj
      have h := product e j
      rw [he j hj, Semiring.mul_zero] at h
      have hz : wedge (v (lo e)) (v (hi e)) j * (s e * s e) = 0 := by
        calc
          _ = -( -(s e * s e) * wedge (v (lo e)) (v (hi e)) j) := by grind
          _ = -0 := congrArg (fun x : F => -x) h.symm
          _ = 0 := by grind
      exact cancelRight (squareNZ e) (hz.trans (Semiring.zero_mul _).symm)
  refine orient g.ns v a D good wedgeAxis cut aNZ ?_
  intro e j
  let δ : F := if e = j then 1 else 0
  let w : F := wedge (v (lo e)) (v (hi e)) j
  let d : F := D (lo e) j - D (hi e) j
  change a e * d = (a e)^2 * δ + w
  have diff : P e j - Q e j = s e * d := hdiff e j
  have pEntry : P e j = P e e * δ := by
    by_cases h : e = j
    · subst j
      simp only [δ, ite_true, Semiring.mul_one]
    · simp only [δ, ite_eq_right h, Semiring.mul_zero]
      exact (pAxis e).2 j (Ne.symm h)
  apply cancelRight (squareNZ e)
  calc
    (a e * d) * (s e * s e) = (a e * s e) * (s e * d) := by grind
    _ = P e e * (P e j - Q e j) := by rw [scaled e, ← diff]
    _ = (P e e * P e e) * δ - P e e * Q e j := by rw [pEntry]; grind
    _ = ((a e)^2 * δ + w) * (s e * s e) := by
      rw [product e j, ← scaled e]
      change ((a e * s e) * (a e * s e)) * δ - (-(s e * s e) * w) = _
      grind

#print axioms noFrame

end GramObstructions.C42
