import TallBox.MidCore
import TallBox.Mid8Part
-- The next import is not needed for the proof. It makes Lake build the heavy files one at a time.
import TallBox.Mid8PieceB

/-! One piece of the 4 × 5 × 6 check, done by Lean itself without loading Mathlib. Written by Bonnie. -/

set_option maxRecDepth 1000000

namespace TallBox.Mid.Split8

/-- S1 stepA: 34 p's (filtered through big). -/
theorem s1_stepA : stepA (lcount 7 15 25 30) (big (avoid (lcode 7 15 25 30) 14)) (rest14 (lcount 7 15 25 30) (avoid (lcode 7 15 25 30) 14)) = true := by decide +kernel

end TallBox.Mid.Split8
