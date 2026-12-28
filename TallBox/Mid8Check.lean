import TallBox.Mid7
import TallBox.MidCore

/-! Finite check for the 4 × 5 × 6 block, done by Lean itself: the first layers. The definitions are in `MidCore`. Written by Claude. -/

namespace TallBox.Mid

/-- The first layers: 14 cells, at most 9 rectangles, rows in increasing order. -/
def firsts14 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(15, 23, 26, 28), (15, 19, 30, 28), (7, 27, 30, 28), (15, 19, 28, 30),
   (7, 27, 28, 30), (15, 30, 19, 28), (15, 22, 27, 28), (7, 30, 27, 28),
   (15, 22, 25, 30), (7, 26, 29, 30), (30, 15, 19, 28), (30, 7, 27, 28),
   (14, 23, 27, 28), (14, 23, 25, 30), (14, 19, 29, 30), (15, 27, 19, 28),
   (15, 19, 27, 28), (27, 15, 19, 28), (11, 23, 27, 28), (23, 7, 27, 28),
   (7, 23, 27, 28), (15, 21, 25, 30), (7, 29, 25, 30), (7, 25, 29, 30),
   (29, 7, 25, 30), (13, 23, 25, 30), (13, 19, 29, 30), (23, 7, 25, 30),
   (7, 23, 25, 30), (11, 19, 29, 30)]

end TallBox.Mid
