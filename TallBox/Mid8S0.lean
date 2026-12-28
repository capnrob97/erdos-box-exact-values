import TallBox.Mid8Check
import TallBox.Mid8Join

/-! The search from one starting layer. The statement was written by Claude, the pieces behind it by Bonnie. -/

namespace TallBox.Mid

theorem start14_ok_0 : check2 (lcount 7 11 29 30) (avoid (lcode 7 11 29 30) 14) = true := Split8.start14_ok_0

end TallBox.Mid
