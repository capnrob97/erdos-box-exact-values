import TallBox.Mid4Lists
import TallBox.Mid4Piece1
import TallBox.Mid4Piece2
import TallBox.Mid4Piece3
import TallBox.Mid4Piece4
import TallBox.Mid4Piece5
import TallBox.Mid4Piece5b
import TallBox.Mid4Piece5c
import TallBox.Mid4Piece6
import TallBox.Mid4Piece7

/-! The pieces of the search, joined. Written by Bonnie. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
namespace TallBox.Mid

theorem piece12 : part (P1 ++ P2) 5 (code diagMask rectMasks) 30 layerCodes = true :=
  part_append P1 P2 5 (code diagMask rectMasks) 30 layerCodes piece1 piece2

theorem piece123 : part (P1 ++ P2 ++ P3) 5 (code diagMask rectMasks) 30 layerCodes = true :=
  part_append (P1 ++ P2) P3 5 (code diagMask rectMasks) 30 layerCodes piece12 piece3

theorem piece1234 : part (P1 ++ P2 ++ P3 ++ P4) 5 (code diagMask rectMasks) 30 layerCodes = true :=
  part_append (P1 ++ P2 ++ P3) P4 5 (code diagMask rectMasks) 30 layerCodes piece123 piece4

theorem piece12345 : part (P1 ++ P2 ++ P3 ++ P4 ++ P5) 5 (code diagMask rectMasks) 30 layerCodes = true :=
  part_append (P1 ++ P2 ++ P3 ++ P4) P5 5 (code diagMask rectMasks) 30 layerCodes piece1234 piece5

theorem piece12345b : part (P1 ++ P2 ++ P3 ++ P4 ++ P5 ++ P5b) 5 (code diagMask rectMasks) 30 layerCodes = true :=
  part_append (P1 ++ P2 ++ P3 ++ P4 ++ P5) P5b 5 (code diagMask rectMasks) 30 layerCodes piece12345 piece5b

theorem piece12345bc : part (P1 ++ P2 ++ P3 ++ P4 ++ P5 ++ P5b ++ P5c) 5 (code diagMask rectMasks) 30 layerCodes = true :=
  part_append (P1 ++ P2 ++ P3 ++ P4 ++ P5 ++ P5b) P5c 5 (code diagMask rectMasks) 30 layerCodes piece12345b piece5c

theorem piece12345bc6 : part (P1 ++ P2 ++ P3 ++ P4 ++ P5 ++ P5b ++ P5c ++ P6) 5 (code diagMask rectMasks) 30 layerCodes = true :=
  part_append (P1 ++ P2 ++ P3 ++ P4 ++ P5 ++ P5b ++ P5c) P6 5 (code diagMask rectMasks) 30 layerCodes piece12345bc piece6

theorem piece12345bc67 : part (P1 ++ P2 ++ P3 ++ P4 ++ P5 ++ P5b ++ P5c ++ P6 ++ P7) 5 (code diagMask rectMasks) 30 layerCodes = true :=
  part_append (P1 ++ P2 ++ P3 ++ P4 ++ P5 ++ P5b ++ P5c ++ P6) P7 5 (code diagMask rectMasks) 30 layerCodes piece12345bc6 piece7

theorem search_ok : search 6 (code diagMask rectMasks) 30 layerCodes = true := by
  have layer_len : layerCodes.length = 402 := by rfl
  have P : P1 ++ P2 ++ P3 ++ P4 ++ P5 ++ P5b ++ P5c ++ P6 ++ P7 = layerCodes := by
    unfold P1 P2 P3 P4 P5 P5b P5c P6 P7
    rw [List.drop_zero]
    rw [← List.take_add]
    have h₂₀₀ : List.drop (100+100) layerCodes = List.drop 200 layerCodes := by rfl
    rw [← h₂₀₀]
    rw [← List.take_add]
    have h₃₀₀ : List.drop (100+100+100) layerCodes = List.drop 300 layerCodes := by rfl
    rw [← h₃₀₀]
    rw [← List.take_add]
    have h₃₂₅ : List.drop (100+100+100+25) layerCodes = List.drop 325 layerCodes := by rfl
    rw [← h₃₂₅]
    rw [← List.take_add]
    have h₃₃₈ : List.drop (100+100+100+25+13) layerCodes = List.drop 338 layerCodes := by rfl
    rw [← h₃₃₈]
    rw [← List.take_add]
    have h₃₄₄ : List.drop (100+100+100+25+13+6) layerCodes = List.drop 344 layerCodes := by rfl
    rw [← h₃₄₄]
    rw [← List.take_add]
    have h₃₅₀ : List.drop (100+100+100+25+13+6+6) layerCodes = List.drop 350 layerCodes := by rfl
    rw [← h₃₅₀]
    rw [← List.take_add]
    have h₃₇₅ : List.drop (100+100+100+25+13+6+6+25) layerCodes = List.drop 375 layerCodes := by rfl
    rw [← h₃₇₅]
    rw [← List.take_add]
    have h₄₀₂ : (100+100+100+25+13+6+6+25+27) = 402 := by rfl
    rw [h₄₀₂, ← layer_len, List.take_length]
  have h_part : part layerCodes 5 (code diagMask rectMasks) 30 layerCodes = true := by
    rw [← P]
    exact piece12345bc67
  exact part_implies_search 5 (code diagMask rectMasks) 30 layerCodes h_part

end TallBox.Mid
