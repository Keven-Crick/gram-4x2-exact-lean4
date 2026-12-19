-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.WedgePair

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

def mv4 (E : Mat F 4 4) (x : I → F) : I → F :=
  fun i => finSum 4 (fun j => E i j * x j)

private theorem sumFour (f : I → F) :
    finSum 4 f = 0 + f 0 + f 1 + f 2 + f 3 := rfl

private theorem sumSix (f : J → F) :
    finSum 6 f = 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := rfl

theorem wedgeMap (E : Mat F 4 4) (x y : I → F) :
    act (c2 E) (wedge x y) = wedge (mv4 E x) (mv4 E y) := by
  funext i
  simp only [act, sumSix, c2, wedge, mv4, sumFour,
    show lo 0 = 0 from rfl, show hi 0 = 1 from rfl,
    show lo 1 = 0 from rfl, show hi 1 = 2 from rfl,
    show lo 2 = 0 from rfl, show hi 2 = 3 from rfl,
    show lo 3 = 1 from rfl, show hi 3 = 2 from rfl,
    show lo 4 = 1 from rfl, show hi 4 = 3 from rfl,
    show lo 5 = 2 from rfl, show hi 5 = 3 from rfl]
  grind

private theorem undoColumn {n : Nat} (L E : Mat F n n)
    (h : mul L E = eye F n) (x : Fin n → F) (i : Fin n) :
    finSum n (fun j => L i j * finSum n (fun k => E j k * x k)) = x i := by
  let X : Mat F n 1 := fun k _ => x k
  change mul L (mul E X) i 0 = X i 0
  rw [← mul_assoc, h, eye_mul]

theorem undo4 (L E : Mat F 4 4) (h : mul L E = eye F 4) (x : I → F) :
    mv4 L (mv4 E x) = x := by
  funext i
  exact undoColumn L E h x i

private theorem compoundMul (L E : Mat F 4 4) :
    mul (c2 L) (c2 E) = c2 (mul L E) := by
  funext i j
  let x : I → F := fun k => E k (lo j)
  let y : I → F := fun k => E k (hi j)
  have column (A : Mat F 4 4) (k : J) :
      c2 A k j = wedge (fun r => A r (lo j)) (fun r => A r (hi j)) k := by
    unfold c2 wedge; grind
  have he : (fun k => c2 E k j) = wedge x y := funext (column E)
  change act (c2 L) (fun k => c2 E k j) i = c2 (mul L E) i j
  rw [he, wedgeMap]
  exact (column (mul L E) i).symm

private theorem compoundEye : c2 (eye F 4) = eye F 6 := by
  have casesJ : ∀ i : J, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    decide
  funext i j
  rcases casesJ i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases casesJ j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (disch := decide) only [c2, lo, hi, eye, ite_eq_left, ite_eq_right] <;> grind

theorem undo6 (L E : Mat F 4 4) (h : mul L E = eye F 4) (v : J → F) :
    act (c2 L) (act (c2 E) v) = v := by
  have hc : mul (c2 L) (c2 E) = eye F 6 := by
    rw [compoundMul, h, compoundEye]
  funext i
  exact undoColumn (c2 L) (c2 E) hc v i

end GramObstructions.C42
