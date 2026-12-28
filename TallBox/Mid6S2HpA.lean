import TallBox.Mid6LDefs

/-! Cases of the 4 × 5 × 5 check for the third starting layer, without loading Mathlib. Written by Clyde. -/

namespace TallBox.Mid

private def s2v : Nat := lcode 7 27 29 30
private def s2r : Nat := lcount 7 27 29 30

set_option Elab.async false

set_option maxRecDepth 1000000 in
/-- p index 16, 4 partner(s). -/
theorem hp16 : lightPair s2v s2r (21673651724129792, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 17, 4 partner(s). -/
theorem hp17 : lightPair s2v s2r (21532875715323392, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 35, 4 partner(s). -/
theorem hp35 : lightPair s2v s2r (72078770408259718, 12, 15) = true := by decide +kernel

end TallBox.Mid
