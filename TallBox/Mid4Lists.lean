import TallBox.Mid4Part

/-! The lists for the pieces of the search. Written by Bonnie. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
namespace TallBox.Mid

abbrev P1 : List (Nat × Nat) := List.take 100 (List.drop 0 layerCodes)
abbrev P2 : List (Nat × Nat) := List.take 100 (List.drop 100 layerCodes)
abbrev P3 : List (Nat × Nat) := List.take 100 (List.drop 200 layerCodes)
abbrev P4 : List (Nat × Nat) := List.take 25 (List.drop 300 layerCodes)
abbrev P5 : List (Nat × Nat) := List.take 13 (List.drop 325 layerCodes)
abbrev P5b : List (Nat × Nat) := List.take 6 (List.drop 338 layerCodes)
abbrev P5c : List (Nat × Nat) := List.take 6 (List.drop 344 layerCodes)
abbrev P6 : List (Nat × Nat) := List.take 25 (List.drop 350 layerCodes)
abbrev P7 : List (Nat × Nat) := List.take 27 (List.drop 375 layerCodes)

end TallBox.Mid
