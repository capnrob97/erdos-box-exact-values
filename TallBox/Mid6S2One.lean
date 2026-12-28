import TallBox.Mid6LDefs
-- The next import is not needed for the proof. It makes Lake build the heavy files one at a time.
import TallBox.Mid6S2Two

/-! Cases of the 4 × 5 × 5 check for the third starting layer, without loading Mathlib. Written by Clyde. -/

namespace TallBox.Mid

private def s2v : Nat := lcode 7 27 29 30
private def s2r : Nat := lcount 7 27 29 30

set_option Elab.async false


set_option maxRecDepth 1000000 in
/-- p index 2, 1 partner(s). -/
theorem hp2 : lightPair s2v s2r (21539472518751236, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 4, 1 partner(s). -/
theorem hp4 : lightPair s2v s2r (21409768983794720, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 10, 1 partner(s). -/
theorem hp10 : lightPair s2v s2r (21684646708286472, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 12, 1 partner(s). -/
theorem hp12 : lightPair s2v s2r (21409730496898112, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 18, 1 partner(s). -/
theorem hp18 : lightPair s2v s2r (21539472518678028, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 19, 1 partner(s). -/
theorem hp19 : lightPair s2v s2r (21684646708250124, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 22, 1 partner(s). -/
theorem hp22 : lightPair s2v s2r (21409691674383968, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 24, 1 partner(s). -/
theorem hp24 : lightPair s2v s2r (21409691842192992, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 28, 1 partner(s). -/
theorem hp28 : lightPair s2v s2r (41679331157094402, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 29, 1 partner(s). -/
theorem hp29 : lightPair s2v s2r (82211869537349634, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 32, 1 partner(s). -/
theorem hp32 : lightPair s2v s2r (18035575030415494, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 33, 1 partner(s). -/
theorem hp33 : lightPair s2v s2r (82211869536821382, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 36, 1 partner(s). -/
theorem hp36 : lightPair s2v s2r (18035291563360390, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 40, 1 partner(s). -/
theorem hp40 : lightPair s2v s2r (41679331156562186, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 42, 1 partner(s). -/
theorem hp42 : lightPair s2v s2r (18035433464398090, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 44, 1 partner(s). -/
theorem hp44 : lightPair s2v s2r (18035291731132682, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 52, 1 partner(s). -/
theorem hp52 : lightPair s2v s2r (41660048919937040, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 53, 1 partner(s). -/
theorem hp53 : lightPair s2v s2r (82192445566435344, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 58, 1 partner(s). -/
theorem hp58 : lightPair s2v s2r (2400096464421040, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 60, 1 partner(s). -/
theorem hp60 : lightPair s2v s2r (2399271831027888, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 61, 1 partner(s). -/
theorem hp61 : lightPair s2v s2r (82191861450883248, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 66, 1 partner(s). -/
theorem hp66 : lightPair s2v s2r (2545231999287632, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 68, 1 partner(s). -/
theorem hp68 : lightPair s2v s2r (41659430444646736, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 69, 1 partner(s). -/
theorem hp69 : lightPair s2v s2r (2544544804684112, 14, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 0, 0 partner(s). -/
theorem hp0 : lightPair s2v s2r (21540099583902724, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 1, 0 partner(s). -/
theorem hp1 : lightPair s2v s2r (82338694551380996, 16, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 6, 0 partner(s). -/
theorem hp6 : lightPair s2v s2r (21409691674981408, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 7, 0 partner(s). -/
theorem hp7 : lightPair s2v s2r (82190771767850016, 16, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 8, 0 partner(s). -/
theorem hp8 : lightPair s2v s2r (21685235118769160, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 9, 0 partner(s). -/
theorem hp9 : lightPair s2v s2r (41951433439876104, 16, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 14, 0 partner(s). -/
theorem hp14 : lightPair s2v s2r (21409691842753600, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 15, 0 partner(s). -/
theorem hp15 : lightPair s2v s2r (41658336634582080, 16, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 26, 0 partner(s). -/
theorem hp26 : lightPair s2v s2r (41680164380217346, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 27, 0 partner(s). -/
theorem hp27 : lightPair s2v s2r (82212561026555906, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 30, 0 partner(s). -/
theorem hp30 : lightPair s2v s2r (82339004862701702, 16, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 38, 0 partner(s). -/
theorem hp38 : lightPair s2v s2r (41951743751229706, 16, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 48, 0 partner(s). -/
theorem hp48 : lightPair s2v s2r (18035291562574734, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 49, 0 partner(s). -/
theorem hp49 : lightPair s2v s2r (292755892994958, 16, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 50, 0 partner(s). -/
theorem hp50 : lightPair s2v s2r (18035291730477966, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 51, 0 partner(s). -/
theorem hp51 : lightPair s2v s2r (147478792110990, 16, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 54, 0 partner(s). -/
theorem hp54 : lightPair s2v s2r (41659430445498384, 15, 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- p index 55, 0 partner(s). -/
theorem hp55 : lightPair s2v s2r (82191861451571216, 15, 15) = true := by decide +kernel
