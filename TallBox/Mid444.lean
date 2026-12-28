import TallBox.Mid

/-! The 4 × 4 × 4 cube. The upper limit is in `Mid.lean` (proof by Clyde); the example and this file are by Claude. -/

namespace TallBox.Mid
open TallBox.Small TallBox.Bases Finset

/-- 4 layers of a 4 × 4 base; bit `4 * x + y` of a number is cell `(x, y)`. -/
def layers444 : List ℕ := [32254, 49003, 57015, 59325]

set_option maxRecDepth 1000000 in
theorem check444 : layers444.length = 4 ∧ goodList 4 4 layers444 = true ∧
    (layers444.map (cells 4 4)).sum = 49 := by decide +kernel

theorem sizes3_4_4_4 : IsGreatest (Sizes3 4 4 4) 49 := by
  obtain ⟨h1, h2, h3⟩ := check444
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_4_4_4 S hS

end TallBox.Mid
