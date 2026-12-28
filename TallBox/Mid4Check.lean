import TallBox.Mid4Search

/-! Finite checks for the 4 × 4 × 7 block, done by Lean itself. Written by Claude. Takes about two minutes. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

set_option maxRecDepth 1000000 in
theorem codes_ok_0 : ((colMasks.drop 0).take 3).all (fun a => colMasks.all fun b => colMasks.all fun c =>
    colMasks.all fun d => codeOk (a + 2 * b + 4 * c + 8 * d)) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem codes_ok_1 : ((colMasks.drop 3).take 3).all (fun a => colMasks.all fun b => colMasks.all fun c =>
    colMasks.all fun d => codeOk (a + 2 * b + 4 * c + 8 * d)) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem codes_ok_2 : ((colMasks.drop 6).take 2).all (fun a => colMasks.all fun b => colMasks.all fun c =>
    colMasks.all fun d => codeOk (a + 2 * b + 4 * c + 8 * d)) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem codes_ok_3 : ((colMasks.drop 8).take 2).all (fun a => colMasks.all fun b => colMasks.all fun c =>
    colMasks.all fun d => codeOk (a + 2 * b + 4 * c + 8 * d)) = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- Column `y` of the layer `a + 2 * b + 4 * c + 8 * d` is given by `a`, `b`, `c` or `d`. -/
theorem bits_ok : (colMasks.all fun a => colMasks.all fun b => colMasks.all fun c => colMasks.all fun d =>
    (List.range 4).all fun x =>
      (a + 2 * b + 4 * c + 8 * d).testBit (4 * x) == a.testBit (4 * x) &&
      (a + 2 * b + 4 * c + 8 * d).testBit (4 * x + 1) == b.testBit (4 * x) &&
      (a + 2 * b + 4 * c + 8 * d).testBit (4 * x + 2) == c.testBit (4 * x) &&
      (a + 2 * b + 4 * c + 8 * d).testBit (4 * x + 3) == d.testBit (4 * x)) = true := by decide +kernel

theorem col_ok : ∀ T : Finset (Fin 4), T.card = 2 ∨ T.card = 3 →
    ∃ a ∈ colMasks, ∀ x : Fin 4, a.testBit (4 * x.val) = true ↔ x ∈ T := by decide +kernel

/-- A member of `rectList` as a pair of sets. -/
def toRect (r : (ℕ × ℕ) × (ℕ × ℕ)) : Finset (Fin 4) × Finset (Fin 4) :=
  (univ.filter fun x => x.val = r.1.1 ∨ x.val = r.1.2, univ.filter fun y => y.val = r.2.1 ∨ y.val = r.2.2)

set_option maxRecDepth 1000000 in
theorem rectList_ok : rectList.length = 36 ∧ (rectList.map toRect).Nodup ∧
    (∀ r ∈ rectList, r.1.1 < r.1.2 ∧ r.1.2 < 4 ∧ r.2.1 < r.2.2 ∧ r.2.2 < 4) ∧
    ∀ R ∈ powersetCard 2 (univ : Finset (Fin 4)) ×ˢ powersetCard 2 (univ : Finset (Fin 4)),
      ∃ r ∈ rectList, toRect r = R := by decide +kernel

end TallBox.Mid
