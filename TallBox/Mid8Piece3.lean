import TallBox.MidCore
import TallBox.Mid8Part
-- The next import is not needed for the proof. It makes Lake build the heavy files one at a time.
import TallBox.Mid8Piece2

/-! One piece of the 4 × 5 × 6 check, done by Lean itself without loading Mathlib. Written by Bonnie. -/

set_option maxRecDepth 1000000

namespace TallBox.Mid.Split8

/-- S0 stepA piece 3: p's 165..219 of the 220 (filtered through big). -/
theorem s0_stepA_piece3 : partA (lcount 7 11 29 30) (stepA_p_list (big (avoid (lcode 7 11 29 30) 14)) (lcount 7 11 29 30) |>.drop 165 |>.take 55) (big (avoid (lcode 7 11 29 30) 14)) (rest14 (lcount 7 11 29 30) (avoid (lcode 7 11 29 30) 14)) = true := by decide +kernel

end TallBox.Mid.Split8
