import GramObstructions.OrderedField
import GramObstructions.Compound

namespace GramObstructions.C42

open Std Lean.Grind

variable {F : Type u} [Field F]

private theorem partnerCancel {x y : F} (hx : x ≠ 0) (h : x * y = 0) : y = 0 := by
  have hc := congrArg (fun z => x⁻¹ * z) h
  change x⁻¹ * (x * y) = x⁻¹ * 0 at hc
  rwa [← Semiring.mul_assoc, Field.inv_mul_cancel hx, Semiring.one_mul, Semiring.mul_zero] at hc

private theorem partnerMulNe {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 :=
  fun h => hy (partnerCancel hx h)

private theorem partnerLinearNe {a s : F} (hs : s ≠ -(a⁻¹)) : 1 + a * s ≠ 0 := by
  intro hz
  by_cases ha : a = 0
  · have hone : (1 : F) ≠ 0 := by grind
    apply hone
    grind
  · apply hs
    have hc := congrArg (fun z => a⁻¹ * z) hz
    change a⁻¹ * (1 + a * s) = a⁻¹ * 0 at hc
    rw [Semiring.left_distrib, Semiring.mul_one, ← Semiring.mul_assoc,
      Field.inv_mul_cancel ha, Semiring.one_mul, Semiring.mul_zero] at hc
    grind

/-- A nonzero pairing on one line forces both a nonzero determinant value
and a nonzero pairing on the right. -/
theorem partnerExists (ground : Ground F) (a b p q : F) (hp : p ≠ 0)
    (h : ∀ s : F, ∃ d : F, (1+a*s)*(s*s+b*s)*p = d*q) :
    ∃ s d : F, d ≠ 0 ∧ q ≠ 0 ∧ (1+a*s)*(s*s+b*s)*p = d*q := by
  obtain ⟨s, hs⟩ := ground.avoid [0, -b, -(a⁻¹)]
  have hs0 : s ≠ 0 := fun e => hs (by simp [e])
  have hsb : s ≠ -b := fun e => hs (by simp [e])
  have hsa : s ≠ -(a⁻¹) := fun e => hs (by simp [e])
  have hsum : s+b ≠ 0 := by
    intro hz
    apply hsb
    grind
  have hquad : s*s+b*s ≠ 0 := by
    have he : s*s+b*s = s*(s+b) := by grind
    rw [he]
    exact partnerMulNe hs0 hsum
  obtain ⟨d, hd⟩ := h s
  have hprod : d*q ≠ 0 := by
    rw [← hd]
    exact partnerMulNe (partnerMulNe (partnerLinearNe hsa) hquad) hp
  refine ⟨s, d, ?_, ?_, hd⟩
  · intro e
    exact hprod (by rw [e, Semiring.zero_mul])
  · intro e
    exact hprod (by rw [e, Semiring.mul_zero])


/-- Two distinct columns cannot share the determinant multiplier on this line. -/
theorem partnerUnique (ground : Ground F) (A B : Mat F 6 6) (i j k : J)
    (pos : A i j ≠ 0) (pos' : A i k ≠ 0)
    (ikLine : ∃ a b : F, ∀ s : F, ∃ d : F,
      (1+a*s)*(s*s+b*s)*A i k = d*B i k)
    (h : j ≠ k → ∃ a b c : F, ∀ s : F, ∃ d : F,
      (1+a*s)*(s*s+b*s)*A i j = d*B i j ∧
      (1+a*s)*(c*s)*A i k = d*B i k) : j = k := by
  by_cases hjk : j = k
  · exact hjk
  · exfalso
    obtain ⟨a', b', hk⟩ := ikLine
    obtain ⟨_, _, _, hBk, _⟩ := partnerExists ground a' b' (A i k) (B i k) pos' hk
    obtain ⟨a, b, c, hline⟩ := h hjk
    have cancel {x y z : F} (hx : x ≠ 0) (he : x * y = x * z) : y = z := by
      have hc := congrArg (fun w => x⁻¹ * w) he
      change x⁻¹ * (x * y) = x⁻¹ * (x * z) at hc
      simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel hx, Semiring.one_mul] using hc
    have lineValue (s : F) (hs0 : s ≠ 0) (hsa : s ≠ -(a⁻¹)) :
        (A i j * B i k) * (s+b) = c * A i k * B i j := by
      obtain ⟨d, hdj, hdk⟩ := hline s
      apply cancel (partnerMulNe (partnerLinearNe hsa) hs0)
      calc
        ((1+a*s)*s) * ((A i j * B i k) * (s+b)) =
            ((1+a*s)*(s*s+b*s)*A i j) * B i k := by grind
        _ = (d * B i j) * B i k := by rw [hdj]
        _ = (d * B i k) * B i j := by grind
        _ = ((1+a*s)*(c*s)*A i k) * B i j := by rw [hdk]
        _ = ((1+a*s)*s) * (c * A i k * B i j) := by grind
    obtain ⟨s, hs⟩ := ground.avoid [0, -b, -(a⁻¹)]
    obtain ⟨t, ht⟩ := ground.avoid [0, -b, -(a⁻¹), s]
    have hsVal := lineValue s (fun e => hs (by simp [e])) (fun e => hs (by simp [e]))
    have htVal := lineValue t (fun e => ht (by simp [e])) (fun e => ht (by simp [e]))
    have hsum : t+b = s+b := cancel (partnerMulNe pos hBk) (htVal.trans hsVal.symm)
    have hts : t = s := calc
      t = (t+b) + (-b) := by grind
      _ = (s+b) + (-b) := congrArg (fun x => x + (-b)) hsum
      _ = s := by grind
    exact ht (by simp [hts])

end GramObstructions.C42
