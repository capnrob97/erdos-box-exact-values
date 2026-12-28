/-! The definitions of the finite checks for the 4 × 5 × 5 and 4 × 5 × 6 blocks. Written by Claude.
This file needs only the core of Lean, so the large checks can run without loading Mathlib
(that saves about 6 GB of memory for each of them).
Layers are 5 × 4: four columns, each a number below 32 (bit `x` is the cell in row `x`). -/

namespace TallBox.Mid

def r32 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
def r16 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- Number of bits of `x < 32`. -/
def pc (x : Nat) : Nat := (55157063682984551670960690248 >>> (3 * x)) % 8
/-- Number of pairs of bits of `x < 32`. -/
def tr (x : Nat) : Nat := (221167896560720192587308396459169157120 >>> (4 * x)) % 16
/-- The pairs of bits of `x < 32`, one bit for each of the 10 pairs. -/
def pt (x : Nat) : Nat := (2135956255343679839493099021493447318332664257395115489848308382795214557379978826044566856007680 >>> (10 * x)) % 1024
/-- The same, moved to place `i` of six places; place `i` belongs to a pair of columns. -/
def piece (i x : Nat) : Nat := pt x <<< (10 * i)

/-- All filled rectangles of the layer with columns `a b c d`. -/
def lcode (a b c d : Nat) : Nat :=
  piece 0 (a &&& b) ||| (piece 1 (a &&& c) ||| (piece 2 (b &&& c) |||
    (piece 3 (a &&& d) ||| (piece 4 (b &&& d) ||| piece 5 (c &&& d)))))
/-- Their number. -/
def lcount (a b c d : Nat) : Nat :=
  tr (a &&& b) + tr (a &&& c) + tr (b &&& c) + tr (a &&& d) + tr (b &&& d) + tr (c &&& d)
def lsize (a b c d : Nat) : Nat := pc a + pc b + pc c + pc d

/-- The layers with at least `s` cells and without the rectangles in `v`: code, number, size. -/
def avoid (v s : Nat) : List (Nat × Nat × Nat) :=
  r32.flatMap fun a => bif Nat.ble s (pc a + 15) then
    (r32.filter fun b => Nat.ble s (pc a + pc b + 10) && Nat.beq (v &&& piece 0 (a &&& b)) 0).flatMap fun b =>
      (r32.filter fun c => Nat.ble s (pc a + pc c + 10) && Nat.beq (v &&& piece 1 (a &&& c)) 0).flatMap fun c =>
        bif Nat.ble s (pc a + pc b + pc c + 5) && Nat.beq (v &&& piece 2 (b &&& c)) 0 then
          (r32.filter fun d => Nat.ble s (pc a + pc d + 10) && Nat.beq (v &&& piece 3 (a &&& d)) 0).flatMap fun d =>
            bif Nat.ble s (lsize a b c d) && (Nat.beq (v &&& piece 4 (b &&& d)) 0
              && Nat.beq (v &&& piece 5 (c &&& d)) 0) then
              [(lcode a b c d, lcount a b c d, lsize a b c d)] else []
        else [] else []

/-- No two layers of the list are disjoint and have 28 cells together. -/
def noPair (G : List (Nat × Nat × Nat)) : Bool :=
  (G.filter fun g => Nat.ble 14 g.2.2).all fun g =>
    G.all fun h => !(Nat.beq (g.2.2 + h.2.2) 28 && Nat.beq (g.1 &&& h.1) 0)

/-- The search after the first layer, which has `r` rectangles. `L`: the layers that fit next to it. -/
def step (r : Nat) (L : List (Nat × Nat × Nat)) : Bool :=
  (L.filter fun p => Nat.beq p.2.2 15 && (Nat.ble r p.2.1 && Nat.ble (r + 2 * p.2.1) 44)).all fun p =>
    (L.filter fun q => Nat.beq q.2.2 15 && (Nat.ble p.2.1 q.2.1 && (Nat.ble (r + p.2.1 + q.2.1) 44 &&
        Nat.beq (p.1 &&& q.1) 0))).all fun q =>
      noPair ((L.filter fun g => Nat.beq (p.1 &&& g.1) 0).filter fun g => Nat.beq (q.1 &&& g.1) 0)

def check1 (a b c d : Nat) : Bool := step (lcount a b c d) (avoid (lcode a b c d) 13)

/-- No `k` members of the list are pairwise disjoint. -/
def free : Nat → List (Nat × Nat × Nat) → Bool
  | 0, _ => false
  | k + 1, G => G.all fun g => free k (G.filter fun h => Nat.beq (g.1 &&& h.1) 0)

/-- The layers of 14 cells with at least `r` rectangles. -/
def rest14 (r : Nat) (L : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  L.filter fun g => Nat.beq g.2.2 14 && Nat.ble r g.2.1

/-- Sizes 15, 15 and three times 14 after the first layer, which has 14 cells and `r` rectangles. -/
def stepA (r : Nat) (L G : List (Nat × Nat × Nat)) : Bool :=
  (L.filter fun p => Nat.beq p.2.2 15 && Nat.ble (2 * p.2.1 + 4 * r) 60).all fun p =>
    (L.filter fun q => Nat.beq q.2.2 15 && (Nat.ble p.2.1 q.2.1 && (Nat.ble (p.2.1 + q.2.1 + 4 * r) 60 &&
        Nat.beq (p.1 &&& q.1) 0))).all fun q =>
      free 3 ((G.filter fun g => Nat.beq (p.1 &&& g.1) 0).filter fun g => Nat.beq (q.1 &&& g.1) 0)

/-- Sizes 16 and four times 14 after the first layer. -/
def stepB (r : Nat) (L G : List (Nat × Nat × Nat)) : Bool :=
  (L.filter fun p => Nat.beq p.2.2 16 && Nat.ble (p.2.1 + 5 * r) 60).all fun p =>
    free 4 (G.filter fun g => Nat.beq (p.1 &&& g.1) 0)

/-- The layers of 15 or more cells. -/
def big (L : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := L.filter fun g => Nat.ble 15 g.2.2

def check2 (r : Nat) (L : List (Nat × Nat × Nat)) : Bool :=
  stepA r (big L) (rest14 r L) && stepB r (big L) (rest14 r L)

end TallBox.Mid
