import TallBox.Mid4Defs

/-! The search for the 4 × 4 × 7 block cut into pieces: the definition for a part of the list. Written by Bonnie. -/

namespace TallBox.Mid

def part (P : List (Nat × Nat)) (n c k : Nat) (L : List (Nat × Nat)) : Bool :=
match firstZero c 36 with
| none => false
| some i =>
  Nat.ble (6 * (n + 1) + 1) k ||
  P.all fun a => bif a.1.testBit i then
    search n (c ||| a.1) (k - a.2) (L.filter fun b => Nat.beq (a.1 &&& b.1) 0) else true

theorem part_append (P1 P2 : List (Nat × Nat)) (n c k : Nat) (L : List (Nat × Nat)) :
  part P1 n c k L = true →
  part P2 n c k L = true →
  part (P1 ++ P2) n c k L = true := by
  intro h1 h2
  cases hz : firstZero c 36
  next =>
    simp only [part, hz] at *
    contradiction
  next val =>
    simp only [part, hz] at *
    rw [Bool.or_eq_true] at *
    by_cases h_6 : (6 * (n + 1) + 1).ble k
    next => simp_all
    next => simp_all

theorem part_implies_search (n c k : Nat) (L : List (Nat × Nat)) :
  part L n c k L = true → search (n + 1) c k L = true := by
  intro h
  dsimp [part, search] at *
  exact h

end TallBox.Mid
