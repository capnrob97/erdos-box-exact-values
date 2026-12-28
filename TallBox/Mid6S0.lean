import TallBox.Mid6Light

/-! The 4 × 5 × 5 check for the first starting layer. Statement by Claude, proof by Clyde. -/

namespace TallBox.Mid

private def s0v : ℕ := lcode 7 15 27 29
private def s0r : ℕ := lcount 7 15 27 29
private def s0L := lightP s0v s0r

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem start_ok_0 : check1 7 15 27 29 = true := by
  have h : lightCheck1 s0v s0r = true := by
    -- The layer list `lightP` has exactly 32 members, split into five segments;
    -- each segment is decided separately so no single kernel run builds the whole list.
    have hlen : s0L.length = 32 := by decide +kernel
    have h1 : (s0L.take 2).all (lightPair s0v s0r) = true := by decide +kernel
    have h4 : ((s0L.drop 2).take 3).all (lightPair s0v s0r) = true := by decide +kernel
    have h8 : ((s0L.drop 5).take 4).all (lightPair s0v s0r) = true := by decide +kernel
    have h12 : ((s0L.drop 9).take 4).all (lightPair s0v s0r) = true := by decide +kernel
    have hrest : ((s0L.drop 13).take 19).all (lightPair s0v s0r) = true := by decide +kernel
    rw [lightCheck1_eq_all_lightPair]
    show s0L.all (lightPair s0v s0r) = true
    have e2 : s0L = s0L.take 2 ++ s0L.drop 2 := (List.take_append_drop 2 s0L).symm
    rw [e2, List.all_append]
    simp only [Bool.and_eq_true]
    refine ⟨h1, ?_⟩
    have e4 : s0L.drop 2 = (s0L.drop 2).take 3 ++ (s0L.drop 2).drop 3 := (List.take_append_drop 3 _).symm
    rw [e4, List.all_append, List.drop_drop]
    simp only [Bool.and_eq_true]
    refine ⟨h4, ?_⟩
    have e8 : s0L.drop 5 = (s0L.drop 5).take 4 ++ (s0L.drop 5).drop 4 := (List.take_append_drop 4 _).symm
    rw [e8, List.all_append, List.drop_drop]
    simp only [Bool.and_eq_true]
    refine ⟨h8, ?_⟩
    have e12 : s0L.drop 9 = (s0L.drop 9).take 4 ++ (s0L.drop 9).drop 4 := (List.take_append_drop 4 _).symm
    rw [e12, List.all_append, List.drop_drop]
    simp only [Bool.and_eq_true]
    refine ⟨h12, ?_⟩
    have er : s0L.drop 13 = (s0L.drop 13).take 19 ++ (s0L.drop 13).drop 19 := (List.take_append_drop 19 _).symm
    rw [er, List.all_append]
    simp only [Bool.and_eq_true]
    refine ⟨hrest, ?_⟩
    have hnil : s0L.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
    rw [List.drop_drop, hnil, List.all_nil]
  exact step_of_lightCheck1 h

end TallBox.Mid