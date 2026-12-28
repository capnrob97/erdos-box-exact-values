import TallBox.Mid6Check

/-! Memory-light helpers for `check1`. Written by Clyde.

`avoid v s` is a four-fold `flatMap` over the fixed list `r32`; it is split here into
one slice per first column, so that each finite check only has to build one slice at a time. -/

namespace TallBox.Mid

/-- The slices of `avoid`: all layers with first column `a`, at least `s` cells, no rectangle in `v`. -/
def avoidSliceA (v s a : ℕ) : List (ℕ × ℕ × ℕ) :=
  bif Nat.ble s (pc a + 15) then
    (r32.filter fun b => Nat.ble s (pc a + pc b + 10) && Nat.beq (v &&& piece 0 (a &&& b)) 0).flatMap fun b =>
      (r32.filter fun c => Nat.ble s (pc a + pc c + 10) && Nat.beq (v &&& piece 1 (a &&& c)) 0).flatMap fun c =>
        bif Nat.ble s (pc a + pc b + pc c + 5) && Nat.beq (v &&& piece 2 (b &&& c)) 0 then
          (r32.filter fun d => Nat.ble s (pc a + pc d + 10) && Nat.beq (v &&& piece 3 (a &&& d)) 0).flatMap fun d =>
            bif Nat.ble s (lsize a b c d) && (Nat.beq (v &&& piece 4 (b &&& d)) 0
              && Nat.beq (v &&& piece 5 (c &&& d)) 0) then
              [(lcode a b c d, lcount a b c d, lsize a b c d)] else []
        else [] else []

/-- `avoid v s` is the flatten of its 32 slices over the first column. -/
theorem avoid_eq_flatten_map_avoidSliceA (v s : ℕ) :
    avoid v s = (r32.map fun a => avoidSliceA v s a).flatten := rfl

theorem mem_avoid_iff {g : ℕ × ℕ × ℕ} {v s : ℕ} :
    g ∈ avoid v s ↔ ∃ a ∈ r32, g ∈ avoidSliceA v s a := by
  rw [avoid_eq_flatten_map_avoidSliceA, List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hg⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    exact ⟨a, ha, hg⟩
  · rintro ⟨a, ha, hg⟩
    exact ⟨avoidSliceA v s a, List.mem_map.mpr ⟨a, ha, rfl⟩, hg⟩

end TallBox.Mid
