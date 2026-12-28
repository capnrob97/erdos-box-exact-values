import TallBox.Mid4Part
-- The next import is not needed for the proof. It makes Lake build the heavy files one at a time.
import TallBox.Mid4Piece2

/-! One piece of the search for the 4 × 4 × 7 block. Written by Bonnie. -/

set_option maxRecDepth 1000000
namespace TallBox.Mid

theorem piece3 : part (List.take 100 (List.drop 200 layerCodes)) 5 (code diagMask rectMasks) 30 layerCodes = true := by
  decide +kernel +revert

end TallBox.Mid
