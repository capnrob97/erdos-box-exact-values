import TallBox.Mid6Fin

/-! The first layers, with rows in increasing order. Written by Claude. -/

namespace TallBox.Mid

set_option maxRecDepth 1000000 in
theorem firsts_ok : (r16.all fun a => r16.all fun b => !(Nat.ble a b) || r16.all fun c => !(Nat.ble b c) ||
    r16.all fun d => !(Nat.ble c d) || r16.all fun e => !(Nat.ble d e) ||
      (!(Nat.beq (lsize (colOf a b c d e 0) (colOf a b c d e 1) (colOf a b c d e 2) (colOf a b c d e 3)) 15 &&
        Nat.ble (lcount (colOf a b c d e 0) (colOf a b c d e 1) (colOf a b c d e 2) (colOf a b c d e 3)) 14) ||
        firsts.contains (colOf a b c d e 0, colOf a b c d e 1, colOf a b c d e 2, colOf a b c d e 3))) = true := by
  decide +kernel

end TallBox.Mid
