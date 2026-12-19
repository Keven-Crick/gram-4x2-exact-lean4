-- SPDX-License-Identifier: Apache-2.0
import GramObstructions.Row4Bounds

namespace GramObstructions.C42

open Std Lean.Grind

/-- The integer `4 × 2` Gram scheme cast to any field, using ten general products
and eighteen recursive squares. -/
def upper42 (F : Type u) [Field F] : GramScheme F 4 2 10 18 :=
  scheme4x2.ofInt (R := F)

/-- The `4 × 2` upper-bound scheme over the rationals. -/
def upper42Rat : GramScheme Rat 4 2 10 18 :=
  upper42 Rat

end GramObstructions.C42
