import TallBox.Mid4Check

/-! Small finite checks for the 4 × 4 × 7 block. Written by Claude. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- The bits of `cornerMask r` are the four corners of the rectangle. -/
theorem cornerMask_bit : ∀ r ∈ rectList, ∀ x y : Fin 4,
    (cornerMask r).testBit (4 * x.val + y.val) = true ↔ x ∈ (toRect r).1 ∧ y ∈ (toRect r).2 := by
  decide +kernel

theorem cornerMask_lt : ∀ r ∈ rectList, cornerMask r < 2 ^ 16 := by decide +kernel

theorem toRect_mem : ∀ r ∈ rectList,
    toRect r ∈ powersetCard 2 (univ : Finset (Fin 4)) ×ˢ powersetCard 2 (univ : Finset (Fin 4)) := by
  decide +kernel

theorem count_diag : count diagMask rectMasks = 6 := by decide +kernel

/-- The four parts of the check together. -/
theorem codes_ok (a b c d : ℕ) (ha : a ∈ colMasks) (hb : b ∈ colMasks) (hc : c ∈ colMasks)
    (hd : d ∈ colMasks) : codeOk (a + 2 * b + 4 * c + 8 * d) = true := by
  have hs : ∀ a ∈ colMasks, a ∈ (colMasks.drop 0).take 3 ∨ a ∈ (colMasks.drop 3).take 3 ∨
      a ∈ (colMasks.drop 6).take 2 ∨ a ∈ (colMasks.drop 8).take 2 := by decide +kernel
  rcases hs a ha with h | h | h | h
  · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp codes_ok_0 a h) b hb) c hc) d hd
  · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp codes_ok_1 a h) b hb) c hc) d hd
  · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp codes_ok_2 a h) b hb) c hc) d hd
  · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp codes_ok_3 a h) b hb) c hc) d hd

/-- The cells of a layer that is given by its four columns. -/
theorem col_bits (a b c d : ℕ) (ha : a ∈ colMasks) (hb : b ∈ colMasks) (hc : c ∈ colMasks)
    (hd : d ∈ colMasks) (x : Fin 4) :
    (a + 2 * b + 4 * c + 8 * d).testBit (4 * x.val + 0) = a.testBit (4 * x.val) ∧
    (a + 2 * b + 4 * c + 8 * d).testBit (4 * x.val + 1) = b.testBit (4 * x.val) ∧
    (a + 2 * b + 4 * c + 8 * d).testBit (4 * x.val + 2) = c.testBit (4 * x.val) ∧
    (a + 2 * b + 4 * c + 8 * d).testBit (4 * x.val + 3) = d.testBit (4 * x.val) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp bits_ok a ha) b hb) c hc) d hd) x.val (List.mem_range.mpr x.isLt)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end TallBox.Mid
