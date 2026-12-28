import TallBox.Mid6

/-! Small finite checks for stage 7. Written by Claude. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- A set of columns as a number below 16. -/
theorem rowNum_facts : ∀ T : Finset (Fin 4), (∑ y ∈ T, 2 ^ y.val) ∈ r16 ∧
    ∀ y : Fin 4, ((∑ y ∈ T, 2 ^ y.val) >>> y.val) % 2 = if y ∈ T then 1 else 0 := by decide +kernel

/-- The bits of `maskOf T`. -/
theorem mask_bit : ∀ T : Finset (Fin 5), ∀ x : Fin 5, (maskOf T).testBit x.val = decide (x ∈ T) := by decide +kernel

/-- The columns of the three starting layers. -/
theorem start_cols : ∀ s ∈ [(7, 15, 27, 29), (7, 25, 30, 31), (7, 27, 29, 30)],
    (cm (layOf s.1 s.2.1 s.2.2.1 s.2.2.2) 0, cm (layOf s.1 s.2.1 s.2.2.1 s.2.2.2) 1,
      cm (layOf s.1 s.2.1 s.2.2.1 s.2.2.2) 2, cm (layOf s.1 s.2.1 s.2.2.1 s.2.2.2) 3) = s := by decide +kernel

/-- The search was done for all three. -/
theorem start_check : ∀ s ∈ [(7, 15, 27, 29), (7, 25, 30, 31), (7, 27, 29, 30)], check1 s.1 s.2.1 s.2.2.1 s.2.2.2 = true := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact start_ok_0
  · exact start_ok_1
  · exact start_ok_2

/-- A 4 × 5 × 5 block with 72 cells; the encoding is the one of `goodList`. -/
def ex455 : List ℕ := [368413, 783835, 835326, 523125, 1003439]

theorem check455 : ex455.length = 5 ∧ goodList 4 5 ex455 = true ∧ (ex455.map (cells 4 5)).sum = 72 := by decide +kernel

end TallBox.Mid
