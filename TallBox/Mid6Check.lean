import TallBox.Mid5
import TallBox.MidCore

/-! Finite check for the 4 × 5 × 5 block, done by Lean itself: the first layers. The definitions are in `MidCore`. Written by Claude.
Layers are 5 × 4: four columns, each a number below 32 (bit `x` is the cell in row `x`). -/

namespace TallBox.Mid

/-- The first layers: 15 cells, at most 14 rectangles, rows in increasing order. -/
def firsts : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 27, 29, 30), (15, 19, 29, 30), (15, 23, 25, 30), (15, 23, 27, 28), (7, 25, 30, 31),
   (7, 25, 31, 30), (7, 27, 28, 31), (7, 27, 31, 28), (7, 31, 25, 30), (7, 31, 27, 28),
   (15, 19, 28, 31), (15, 19, 31, 28), (15, 31, 19, 28), (19, 27, 29, 30), (21, 27, 29, 30),
   (22, 27, 29, 30), (23, 25, 29, 30), (23, 26, 29, 30), (23, 27, 28, 30), (23, 27, 30, 28),
   (23, 29, 25, 30), (23, 30, 27, 28), (27, 19, 29, 30), (29, 23, 25, 30), (30, 23, 27, 28),
   (31, 7, 25, 30), (31, 7, 27, 28), (31, 15, 19, 28)]

end TallBox.Mid
