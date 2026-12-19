import GramObstructions.Matrix42
import GramObstructions.Scheme
namespace GramObstructions.C42
open Std Lean.Grind
abbrev I := Fin 4
abbrev J := Fin 6
abbrev T := Fin 9

def lo (i : J) : I := if i.val < 3 then 0 else if i.val < 5 then 1 else 2
def hi (i : J) : I := if i.val = 0 then 1 else if i.val = 1 ∨ i.val = 3 then 2 else 3
variable {F : Type u} [Field F]
def wedge (x z : I → F) (i : J) := x (lo i)*z (hi i)-z (lo i)*x (hi i)
def mixed (x y z t : I → F) : Mat F 4 4 := fun i j => x i*t j-z i*y j
def c2 (B : Mat F 4 4) : Mat F 6 6 := fun i j =>
  B (lo i) (lo j)*B (hi i) (hi j)-B (hi i) (lo j)*B (lo i) (hi j)

theorem compound (x y z t : I → F) (i j : J) :
    c2 (mixed x y z t) i j = wedge x z i * wedge y t j := by
  unfold c2 mixed wedge
  grind

def block (W : WeightedSkewDecomp F 4 2 9) (a : Fin 2) : Mat F 6 9 :=
  fun i r => wedge (fun p => W.u r p a) (fun p => W.v r p a) i
def off (W : WeightedSkewDecomp F 4 2 9) (r : T) : Mat F 4 4 :=
  mixed (fun p => W.u r p 0) (fun p => W.u r p 1) (fun p => W.v r p 0) (fun p => W.v r p 1)
def coeff (W : WeightedSkewDecomp F 4 2 9) : Mat F 9 6 := fun r i => W.C r (lo i) (hi i)

theorem blocks (W : WeightedSkewDecomp F 4 2 9) (r : T) (i j : J) :
    c2 (off W r) i j = block W 0 i r * block W 1 j r := compound _ _ _ _ _ _

theorem edges : ∀ i j : J, ((lo i = lo j ∧ hi i = hi j) ↔ i = j) ∧
    ¬ (lo i = hi j ∧ hi i = lo j) := by decide

theorem diagonal (W : WeightedSkewDecomp F 4 2 9) (unit : ∀ i, W.d i = 1) (a : Fin 2) :
    mul (block W a) (coeff W) = eye F 6 := by
  funext i j
  have t := W.decomp (lo j) (hi j) (lo i) (hi i) a a
  simp only [skewBasis,ite_eq_right (edges i j).2,(edges i j).1,unit,ite_true] at t
  unfold mul block coeff wedge eye
  have sw : ∀ a b : F, a*b = b*a := by intros; grind
  rw [finSum_congr (fun r : T => sw (W.u r (lo i) a * W.v r (hi i) a - W.v r (lo i) a * W.u r (hi i) a) (W.C r (lo j) (hi j)))]
  rw [t]
  grind

theorem offZero (W : WeightedSkewDecomp F 4 2 9) (p q : I) (j : J) :
    finSum 9 (fun r => coeff W r j * off W r p q) = 0 := by
  have t := W.decomp (lo j) (hi j) p q 0 1
  simp only [ite_eq_right (show (0 : Fin 2) ≠ 1 by decide)] at t
  unfold coeff off mixed
  rw [t]; grind
end GramObstructions.C42
