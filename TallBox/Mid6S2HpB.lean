import TallBox.Mid6LDefs
-- The next import is not needed for the proof. It makes Lake build the heavy files one at a time.
import TallBox.Mid6S2HpA

/-! Cases of the 4 × 5 × 5 check for the third starting layer, without loading Mathlib. Written by Clyde. -/

namespace TallBox.Mid

private def s2v : Nat := lcode 7 27 29 30
private def s2r : Nat := lcount 7 27 29 30

set_option Elab.async false

set_option maxRecDepth 1000000 in
/-- p index 43, 4 partner(s). -/
theorem hp43 : lightPair s2v s2r (36049831688929546, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 62, 4 partner(s). -/
theorem hp62 : lightPair s2v s2r (9012147077333168, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 70, 4 partner(s). -/
theorem hp70 : lightPair s2v s2r (4512945496310096, 12, 15) = true := by decide +kernel

end TallBox.Mid
