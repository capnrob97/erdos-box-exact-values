import TallBox.MidCore

/-! The light-check definitions for `check1`, split out of `Mid6Light`. Written by Clyde.
This file imports only `TallBox.MidCore`, so the big per-p decides can run without loading Mathlib. -/

namespace TallBox.Mid

/-- The layers of `avoid v 15` that have exactly 15 cells and at least `r` rectangles. -/
def lightA (v r : Nat) : List (Nat × Nat × Nat) :=
  (avoid v 15).filter fun g => Nat.beq g.2.2 15 && Nat.ble r g.2.1

/-- The layers p of `lightA` with the outer condition of `step`. -/
def lightP (v r : Nat) : List (Nat × Nat × Nat) :=
  (lightA v r).filter fun p => Nat.ble r p.2.1 && Nat.ble (r + 2 * p.2.1) 44

/-- The light check: for every p in `lightP` and q satisfying the inner conditions of `step`,
no disjoint size-28 pair in the reduced list `avoid (v ||| p.1 ||| q.1) 13`. -/
def lightCheck1 (v r : Nat) : Bool :=
  (lightP v r).all fun p =>
    ((lightA v r).filter fun q => Nat.ble p.2.1 q.2.1 && (Nat.ble (r + p.2.1 + q.2.1) 44 &&
        Nat.beq (p.1 &&& q.1) 0)).all fun q =>
      noPair (avoid (v ||| p.1 ||| q.1) 13)

/-- The q-check for a single layer p: every admissible q has no size-28 disjoint pair in
the reduced list. -/
def lightPair (v r : Nat) (p : Nat × Nat × Nat) : Bool :=
  ((lightA v r).filter fun q => Nat.ble p.2.1 q.2.1 && (Nat.ble (r + p.2.1 + q.2.1) 44 &&
      Nat.beq (p.1 &&& q.1) 0)).all fun q =>
    noPair (avoid (v ||| p.1 ||| q.1) 13)

end TallBox.Mid
