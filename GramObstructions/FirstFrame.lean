-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.FrameBasis
import GramObstructions.ExteriorMap
import GramObstructions.LastPair

namespace GramObstructions.C42

open Std Lean.Grind

private theorem actUnit {F : Type u} [Field F] (A : Mat F 6 6) (j : J) :
    act A (fun i => eye F 6 i j) = fun i => A i j := by
  funext i
  change finSum 6 (fun k => A i k * eye F 6 k j) = A i j
  rw [finSum_eq_single j (fun k => A i k * eye F 6 k j)]
  · simp only [eye, ite_true, Semiring.mul_one]
  · intro k hk
    simp only [eye, ite_eq_right hk, Semiring.mul_zero]

private theorem unitOnAxis {F : Type u} [Field F] (j : J) :
    OnAxis (fun i => eye F 6 i j) j := by
  constructor
  · change (if j = j then (1 : F) else 0) ≠ 0
    simp only [ite_true]
    grind
  · intro i hi
    simp only [eye, ite_eq_right hi]

theorem firstFrame {F : Type u} [Field F] (x y z t : I → F)
    (hn : pairing (wedge x y) (wedge z t) ≠ 0) :
    ∃ L E : Mat F 4 4, mul L E = eye F 4 ∧
      OnAxis (act (c2 L) (wedge x y)) 0 ∧
      OnAxis (act (c2 L) (wedge z t)) 5 := by
  let E : Mat F 4 4 := fun i j =>
    if j = 0 then x i else if j = 1 then y i else if j = 2 then z i else t i
  obtain ⟨L, h⟩ := frameBasis E (by exact hn)
  have col (j : J) : (fun i => c2 E i j) = wedge (fun k => E k (lo j)) (fun k => E k (hi j)) := by
    funext i; unfold c2 wedge; grind
  have hc0 : (fun i => c2 E i 0) = wedge x y := col 0
  have hc5 : (fun i => c2 E i 5) = wedge z t := col 5
  have h0 := undo6 L E h (fun i => eye F 6 i 0)
  have h5 := undo6 L E h (fun i => eye F 6 i 5)
  rw [actUnit, hc0] at h0
  rw [actUnit, hc5] at h5
  exact ⟨L, E, h, h0.symm ▸ unitOnAxis 0, h5.symm ▸ unitOnAxis 5⟩

theorem preservePair {F : Type u} [Field F] (L E : Mat F 4 4)
    (h : mul L E = eye F 4) (x y : J → F) :
    pairing (act (c2 L) x) (act (c2 L) y) ≠ 0 ↔ pairing x y ≠ 0 := by
  rw [wedgePair]
  constructor
  · intro hn hz
    exact hn (by rw [hz, Semiring.mul_zero])
  · intro hn hz
    have hu := wedgePair L (act (c2 E) x) (act (c2 E) y)
    rw [undo6 L E h x, undo6 L E h y] at hu
    have hd : det4 L ≠ 0 := by
      intro hd
      exact hn (by rw [hu, hd, Semiring.zero_mul])
    grind

#print axioms firstFrame
#print axioms preservePair

end GramObstructions.C42
