import TallBox.Mid6S0
import TallBox.Mid6S1
import TallBox.Mid6S2

/-! Small finite facts for the 4 × 5 × 5 block. Written by Claude. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- A set of rows as a number below 32. -/
def maskOf (T : Finset (Fin 5)) : ℕ := ∑ x ∈ T, 2 ^ x.val

theorem mask_facts : ∀ T : Finset (Fin 5),
    maskOf T ∈ r32 ∧ pc (maskOf T) = T.card ∧ tr (maskOf T) = T.card.choose 2 := by decide +kernel

theorem mask_inter : ∀ T T' : Finset (Fin 5), maskOf T &&& maskOf T' = maskOf (T ∩ T') := by
  decide +kernel

/-- Pieces in different places have no common bit; in the same place only if two rows are shared. -/
theorem piece_disj : ∀ i < 6, ∀ j < 6, ∀ T T' : Finset (Fin 5), (i ≠ j ∨ (T ∩ T').card ≤ 1) →
    piece i (maskOf T) &&& piece j (maskOf T') = 0 := by decide +kernel

/-- The layer with columns `a b c d`. -/
def layOf (a b c d : ℕ) : Finset (Fin 5 × Fin 4) :=
  univ.filter fun p => (![a, b, c, d] p.2).testBit p.1.val = true

/-- Column `y` of the layer whose rows are `w 0, …, w 4` (numbers below 16). -/
def colOf (a b c d e y : ℕ) : ℕ :=
  (a >>> y) % 2 + 2 * ((b >>> y) % 2) + 4 * ((c >>> y) % 2) + 8 * ((d >>> y) % 2) + 16 * ((e >>> y) % 2)

end TallBox.Mid
