import TallBox.MidCore
import TallBox.Mid8Part
import TallBox.Mid8Piece0
import TallBox.Mid8Piece1
import TallBox.Mid8Piece2
import TallBox.Mid8Piece3
import TallBox.Mid8PieceB
import TallBox.Mid8PieceS1

/-! The pieces of the 4 × 5 × 6 check, joined. Written by Bonnie. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace TallBox.Mid.Split8

/-- S0 config -/
def v0 : Nat := lcode 7 11 29 30
def r0 : Nat := lcount 7 11 29 30
def L0 : List (Nat × Nat × Nat) := avoid v0 14

/-- S1 config -/
def v1 : Nat := lcode 7 15 25 30
def r1 : Nat := lcount 7 15 25 30
def L1 : List (Nat × Nat × Nat) := avoid v1 14

/-- Splitting into 4 chunks of 55 recovers the full S0 stepA p-list. -/
theorem s0_ps_append :
  (stepA_p_list (big L0) r0).take 55 ++
  ((stepA_p_list (big L0) r0).drop 55).take 55 ++
  ((stepA_p_list (big L0) r0).drop 110).take 55 ++
  ((stepA_p_list (big L0) r0).drop 165).take 55
  = stepA_p_list (big L0) r0 := by decide

/-- S0 stepA by joining 4 pieces. -/
theorem s0_stepA : stepA r0 (big L0) (rest14 r0 L0) = true := by
  have p0 := s0_stepA_piece0
  have p1 := s0_stepA_piece1
  have p2 := s0_stepA_piece2
  have p3 := s0_stepA_piece3
  have j01 := partA_join r0 ((stepA_p_list (big L0) r0).take 55) (((stepA_p_list (big L0) r0).drop 55).take 55) (big L0) (rest14 r0 L0) p0 p1
  have j012 := partA_join r0 (((stepA_p_list (big L0) r0).take 55) ++ ((stepA_p_list (big L0) r0).drop 55).take 55) (((stepA_p_list (big L0) r0).drop 110).take 55) (big L0) (rest14 r0 L0) j01 p2
  have j0123 := partA_join r0 (((stepA_p_list (big L0) r0).take 55) ++ ((stepA_p_list (big L0) r0).drop 55).take 55 ++ ((stepA_p_list (big L0) r0).drop 110).take 55) (((stepA_p_list (big L0) r0).drop 165).take 55) (big L0) (rest14 r0 L0) j012 p3
  have eq := partA_eq_stepA r0 (big L0) (rest14 r0 L0)
  rw [s0_ps_append] at j0123
  rw [eq] at j0123
  exact j0123

/-- S0: full check2. -/
theorem start14_ok_0 : check2 r0 L0 = true := by
  dsimp [check2]
  rw [Bool.and_eq_true]
  constructor
  · exact s0_stepA
  · dsimp [r0, L0, v0]
    exact s0_stepB

/-- S1 stepB is vacuously true (no p's at v=16). -/
theorem s1_stepB : stepB r1 (big L1) (rest14 r1 L1) = true := by decide

/-- S1: full check2. -/
theorem start14_ok_1 : check2 r1 L1 = true := by
  dsimp [check2]
  rw [Bool.and_eq_true]
  constructor
  · dsimp [r1, L1, v1]
    exact s1_stepA
  · exact s1_stepB

end TallBox.Mid.Split8
