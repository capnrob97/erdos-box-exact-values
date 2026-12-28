import TallBox.Mid6LDefs
-- The next import is not needed for the proof. It makes Lake build the heavy files one at a time.
import TallBox.Mid6S2HpB

/-! Cases of the 4 × 5 × 5 check for the third starting layer, without loading Mathlib. Written by Clyde. -/

namespace TallBox.Mid

private def s2v : Nat := lcode 7 27 29 30
private def s2r : Nat := lcount 7 27 29 30

set_option Elab.async false

set_option maxRecDepth 1000000 in
/-- p index 3, 2 partner(s). -/
theorem hp3 : lightPair s2v s2r (82195758041867268, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 5, 2 partner(s). -/
theorem hp5 : lightPair s2v s2r (82208363802899488, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 11, 2 partner(s). -/
theorem hp11 : lightPair s2v s2r (41667759442007048, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 13, 2 partner(s). -/
theorem hp13 : lightPair s2v s2r (41675928535413824, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 20, 2 partner(s). -/
theorem hp20 : lightPair s2v s2r (18306947119874572, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 21, 2 partner(s). -/
theorem hp21 : lightPair s2v s2r (18161773064552972, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 23, 2 partner(s). -/
theorem hp23 : lightPair s2v s2r (2533283564918368, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 25, 2 partner(s). -/
theorem hp25 : lightPair s2v s2r (2392541949404768, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 31, 2 partner(s). -/
theorem hp31 : lightPair s2v s2r (82208571034972288, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 34, 2 partner(s). -/
theorem hp34 : lightPair s2v s2r (9155510918979718, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 37, 2 partner(s). -/
theorem hp37 : lightPair s2v s2r (72058702324957318, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 39, 2 partner(s). -/
theorem hp39 : lightPair s2v s2r (41676032688271616, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 41, 2 partner(s). -/
theorem hp41 : lightPair s2v s2r (4797046826471690, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 45, 2 partner(s). -/
theorem hp45 : lightPair s2v s2r (36029901178798346, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 46, 2 partner(s). -/
theorem hp46 : lightPair s2v s2r (18307154352145294, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 47, 2 partner(s). -/
theorem hp47 : lightPair s2v s2r (18161877217706894, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 56, 2 partner(s). -/
theorem hp56 : lightPair s2v s2r (82195744083492992, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 59, 2 partner(s). -/
theorem hp59 : lightPair s2v s2r (9155495886651568, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 63, 2 partner(s). -/
theorem hp63 : lightPair s2v s2r (72058762454614192, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 64, 2 partner(s). -/
theorem hp64 : lightPair s2v s2r (41667745483505920, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 67, 2 partner(s). -/
theorem hp67 : lightPair s2v s2r (4797031794114896, 12, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 71, 2 partner(s). -/
theorem hp71 : lightPair s2v s2r (36029931243684176, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 72, 2 partner(s). -/
theorem hp72 : lightPair s2v s2r (2533549853033456, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 73, 2 partner(s). -/
theorem hp73 : lightPair s2v s2r (2392675093660656, 15, 15) = true := by decide +kernel

end TallBox.Mid
