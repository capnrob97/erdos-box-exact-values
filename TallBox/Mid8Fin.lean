import TallBox.Mid8S0
import TallBox.Mid8S1
import TallBox.Mid8First
import TallBox.Mid8Perm

/-! Small finite facts for stage 8. Written by Claude. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- The columns of the two starting layers. -/
theorem start14_cols : ∀ s ∈ [(7, 11, 29, 30), (7, 15, 25, 30)],
    (cm (layOf s.1 s.2.1 s.2.2.1 s.2.2.2) 0, cm (layOf s.1 s.2.1 s.2.2.1 s.2.2.2) 1, cm (layOf s.1 s.2.1 s.2.2.1 s.2.2.2) 2, cm (layOf s.1 s.2.1 s.2.2.1 s.2.2.2) 3) = s := by decide +kernel

/-- The search was done for both. -/
theorem start14_check : ∀ s ∈ [(7, 11, 29, 30), (7, 15, 25, 30)],
    check2 (lcount s.1 s.2.1 s.2.2.1 s.2.2.2) (avoid (lcode s.1 s.2.1 s.2.2.1 s.2.2.2) 14) = true := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact start14_ok_0
  · exact start14_ok_1

/-- A 4 × 5 × 6 block with 85 cells; the encoding is the one of `goodList`. -/
def ex456 : List ℕ := [783215, 835539, 522937, 945902, 908734, 484853]

theorem check456 : ex456.length = 6 ∧ goodList 4 5 ex456 = true ∧ (ex456.map (cells 4 5)).sum = 85 := by decide +kernel

end TallBox.Mid
