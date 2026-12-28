import TallBox.Mid6Light
-- The next import is not needed for the proof. It makes Lake build the heavy files one at a time.
import TallBox.Mid6S0

/-! The 4 × 5 × 5 check for the second starting layer. Statement by Claude, proof by Clyde. -/

namespace TallBox.Mid

set_option maxRecDepth 1000000 in
theorem start_ok_1 : check1 7 25 30 31 = true := by
  have h : lightCheck1 (lcode 7 25 30 31) (lcount 7 25 30 31) = true := by decide +kernel
  exact step_of_lightCheck1 h

end TallBox.Mid
