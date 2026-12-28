import TallBox.Mid
namespace TallBox.Mid
open TallBox.Small TallBox.Bases Finset

/-! Example found and checked by Bonnie, upper limit by Clyde. -/

/-- 6 layers of a 3 × 4 base; bit `4 * x + y` of a number is cell `(x, y)`. -/
def layers346 : List ℕ := [3511, 3435, 1982, 3709, 3047, 3803]

set_option maxRecDepth 1000000 in
theorem check346 :
  layers346.length = 6 ∧
  goodList 3 4 layers346 = true ∧
  (layers346.map (cells 3 4)).sum = 53 := by
  decide +kernel

theorem sizes3_3_4_6 : IsGreatest (Sizes3 3 4 6) 53 := by
  obtain ⟨h1, h2, h3⟩ := check346
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_3_4_6 S hS

end TallBox.Mid
