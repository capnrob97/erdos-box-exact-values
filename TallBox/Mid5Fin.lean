import TallBox.Mid4Check

/-! Small finite checks for stage 5. Written by Claude. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- The layer `diagMask` is the layer `x ≠ y`. -/
theorem mem_diag : ∀ x y : Fin 4, (x, y) ∈ layerSet 4 4 diagMask ↔ x ≠ y := by decide +kernel

set_option maxRecDepth 1000000 in
/-- A layer with one empty cell `(f y, y)` in each column `y` and only 6 filled rectangles has its
empty cells in different rows. -/
theorem inj_of_six : ∀ f : Fin 4 → Fin 4,
    (rects (univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ f p.2)).card = 6 → Function.Injective f := by
  decide +kernel

/-- A 4 × 4 × 7 block with 80 filled cells. -/
def ex447 : List ℕ := [0b1010110110111100, 0b1011111001110101, 0b0111111011011011,
  0b1101101111100111, 0b1101011110111110, 0b1110110101111011, 0b1011011111001101]

theorem check447 : ex447.length = 7 ∧ goodList 4 4 ex447 = true ∧ (ex447.map (cells 4 4)).sum = 80 := by
  decide +kernel

end TallBox.Mid
