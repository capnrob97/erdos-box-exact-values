import TallBox.Mid8Fin

/-! The 4 × 5 × 6 block. Statements by Claude, proofs by Clyde. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- 16a1 -/
theorem free_sound (T : List (ℕ × ℕ × ℕ)) : ∀ G : List (ℕ × ℕ × ℕ), (∀ x ∈ T, x ∈ G) →
    T.Pairwise (fun x y => x.1 &&& y.1 = 0) → free T.length G = true → False := by
  induction T with
  | nil => intro G _ _ hG; simp [free] at hG
  | cons a l ih =>
    intro G hmem hpw hfr
    rw [List.pairwise_cons] at hpw
    obtain ⟨hd, hp⟩ := hpw
    have ht := List.all_eq_true.mp hfr a (hmem a (by simp))
    apply ih (G.filter fun h => Nat.beq (a.1 &&& h.1) 0) ?_ ?_ ht
    · intro x hx
      exact List.mem_filter.mpr ⟨hmem x (List.mem_cons.mpr (Or.inr hx)), Nat.beq_eq.mpr (hd x hx)⟩
    · exact hp

/-- 16a2 -/
theorem mem_rest14 (r : ℕ) (L : List (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ) (hg : g ∈ L) (h14 : g.2.2 = 14) (hr : r ≤ g.2.1) :
    g ∈ rest14 r L := by
  unfold rest14
  exact List.mem_filter.mpr ⟨hg, Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr h14, Nat.ble_eq.mpr hr⟩⟩

/-- 16a2b -/
theorem mem_big (L : List (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ) (hg : g ∈ L) (h15 : 15 ≤ g.2.2) : g ∈ big L := by
  unfold big
  exact List.mem_filter.mpr ⟨hg, Nat.ble_eq.mpr h15⟩

/-- 16a3 -/
theorem stepA_sound (r : ℕ) (L G : List (ℕ × ℕ × ℕ)) (hL : stepA r L G = true) (p q x y z : ℕ × ℕ × ℕ)
    (hp : p ∈ L) (hq : q ∈ L) (hx : x ∈ G) (hy : y ∈ G) (hz : z ∈ G) (hp15 : p.2.2 = 15) (hq15 : q.2.2 = 15)
    (hpq : p.2.1 ≤ q.2.1) (h60 : p.2.1 + q.2.1 + 4 * r ≤ 60)
    (h : [p, q, x, y, z].Pairwise fun u v => u.1 &&& v.1 = 0) : False := by
  obtain ⟨hpall, hrest⟩ := List.pairwise_cons.mp h
  have hpq0 : p.1 &&& q.1 = 0 := hpall q (by simp)
  have hpx0 : p.1 &&& x.1 = 0 := hpall x (by simp)
  have hpy0 : p.1 &&& y.1 = 0 := hpall y (by simp)
  have hpz0 : p.1 &&& z.1 = 0 := hpall z (by simp)
  obtain ⟨hqall, hxyz⟩ := List.pairwise_cons.mp hrest
  have hqx0 : q.1 &&& x.1 = 0 := hqall x (by simp)
  have hqy0 : q.1 &&& y.1 = 0 := hqall y (by simp)
  have hqz0 : q.1 &&& z.1 = 0 := hqall z (by simp)
  have hx' : x ∈ (G.filter fun g => Nat.beq (p.1 &&& g.1) 0).filter fun g => Nat.beq (q.1 &&& g.1) 0 :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hx, Nat.beq_eq.mpr hpx0⟩, Nat.beq_eq.mpr hqx0⟩
  have hy' : y ∈ (G.filter fun g => Nat.beq (p.1 &&& g.1) 0).filter fun g => Nat.beq (q.1 &&& g.1) 0 :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hy, Nat.beq_eq.mpr hpy0⟩, Nat.beq_eq.mpr hqy0⟩
  have hz' : z ∈ (G.filter fun g => Nat.beq (p.1 &&& g.1) 0).filter fun g => Nat.beq (q.1 &&& g.1) 0 :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hz, Nat.beq_eq.mpr hpz0⟩, Nat.beq_eq.mpr hqz0⟩
  have hfree : free 3 ((G.filter fun g => Nat.beq (p.1 &&& g.1) 0).filter fun g => Nat.beq (q.1 &&& g.1) 0) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hL p
      (List.mem_filter.mpr ⟨hp, Bool.and_eq_true_iff.mpr
        ⟨Nat.beq_eq.mpr hp15, Nat.ble_eq.mpr (by omega)⟩⟩)) q
      (List.mem_filter.mpr ⟨hq, Bool.and_eq_true_iff.mpr
        ⟨Nat.beq_eq.mpr hq15, Bool.and_eq_true_iff.mpr
          ⟨Nat.ble_eq.mpr hpq,
            Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr h60, Nat.beq_eq.mpr hpq0⟩⟩⟩⟩)
  exact free_sound [x, y, z] _ (by
    intro t ht
    have : t = x ∨ t = y ∨ t = z := by simpa using ht
    rcases this with rfl | rfl | rfl
    · exact hx'
    · exact hy'
    · exact hz') hxyz hfree

/-- 16a4 -/
theorem stepB_sound (r : ℕ) (L G : List (ℕ × ℕ × ℕ)) (hL : stepB r L G = true) (p w x y z : ℕ × ℕ × ℕ)
    (hp : p ∈ L) (hw : w ∈ G) (hx : x ∈ G) (hy : y ∈ G) (hz : z ∈ G) (hp16 : p.2.2 = 16) (h60 : p.2.1 + 5 * r ≤ 60)
    (h : [p, w, x, y, z].Pairwise fun u v => u.1 &&& v.1 = 0) : False := by
  obtain ⟨hpall, hrest⟩ := List.pairwise_cons.mp h
  have hpw0 : p.1 &&& w.1 = 0 := hpall w (by simp)
  have hpx0 : p.1 &&& x.1 = 0 := hpall x (by simp)
  have hpy0 : p.1 &&& y.1 = 0 := hpall y (by simp)
  have hpz0 : p.1 &&& z.1 = 0 := hpall z (by simp)
  have hw' : w ∈ G.filter fun g => Nat.beq (p.1 &&& g.1) 0 :=
    List.mem_filter.mpr ⟨hw, Nat.beq_eq.mpr hpw0⟩
  have hx' : x ∈ G.filter fun g => Nat.beq (p.1 &&& g.1) 0 :=
    List.mem_filter.mpr ⟨hx, Nat.beq_eq.mpr hpx0⟩
  have hy' : y ∈ G.filter fun g => Nat.beq (p.1 &&& g.1) 0 :=
    List.mem_filter.mpr ⟨hy, Nat.beq_eq.mpr hpy0⟩
  have hz' : z ∈ G.filter fun g => Nat.beq (p.1 &&& g.1) 0 :=
    List.mem_filter.mpr ⟨hz, Nat.beq_eq.mpr hpz0⟩
  have hfree : free 4 (G.filter fun g => Nat.beq (p.1 &&& g.1) 0) = true :=
    List.all_eq_true.mp hL p
      (List.mem_filter.mpr ⟨hp, Bool.and_eq_true_iff.mpr
        ⟨Nat.beq_eq.mpr hp16, Nat.ble_eq.mpr h60⟩⟩)
  exact free_sound [w, x, y, z] _ (by
    intro t ht
    have : t = w ∨ t = x ∨ t = y ∨ t = z := by simpa using ht
    rcases this with rfl | rfl | rfl | rfl
    · exact hw'
    · exact hx'
    · exact hy'
    · exact hz') hrest hfree

/-- 16b1 -/
theorem six_mul_card_54 (A : Finset (Fin 5 × Fin 4)) : 6 * A.card ≤ (rects A).card + 78 := by
  have h := count_layer A 3 2
  have hc1 : Nat.choose 5 2 = 10 := by decide
  have hc2 : Nat.choose (2 + 1) 2 = 3 := by decide
  have hc3 : Nat.choose (3 + 1) 2 = 6 := by decide
  simp only [hc1, hc2, hc3] at h
  omega

/-- 16c1 -/
theorem sorted_first14 (A : Finset (Fin 5 × Fin 4)) (hA : Monotone (rowNum A)) (h14 : A.card = 14)
    (h9 : (rects A).card ≤ 9) : (cm A 0, cm A 1, cm A 2, cm A 3) ∈ firsts14 := by
  have hr : ∀ x : Fin 5, rowNum A x ∈ r16 := fun x => (rowNum_facts _).1
  have m01 : rowNum A 0 ≤ rowNum A 1 := hA (by decide)
  have m12 : rowNum A 1 ≤ rowNum A 2 := hA (by decide)
  have m23 : rowNum A 2 ≤ rowNum A 3 := hA (by decide)
  have m34 : rowNum A 3 ≤ rowNum A 4 := hA (by decide)
  have hs : lsize (cm A 0) (cm A 1) (cm A 2) (cm A 3) = 14 := by
    have h : (info A).2.2 = A.card := info_size A
    simp only [info] at h
    rw [h, h14]
  have hc : lcount (cm A 0) (cm A 1) (cm A 2) (cm A 3) ≤ 9 := by
    have h : (info A).2.1 = (rects A).card := info_count A
    simp only [info] at h
    rw [h]
    exact h9
  have e0 : colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 0 = cm A 0 :=
    colOf_rowNum A ⟨0, by decide⟩
  have e1 : colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 1 = cm A 1 :=
    colOf_rowNum A ⟨1, by decide⟩
  have e2 : colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 2 = cm A 2 :=
    colOf_rowNum A ⟨2, by decide⟩
  have e3 : colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 3 = cm A 3 :=
    colOf_rowNum A ⟨3, by decide⟩
  -- descent through firsts14_ok: instantiate each binder, then drop the order condition
  have h1 := List.all_eq_true.mp firsts14_ok _ (hr 0)
  have h2 := List.all_eq_true.mp h1 _ (hr 1)
  rw [Nat.ble_eq.mpr m01, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 _ (hr 2)
  rw [Nat.ble_eq.mpr m12, Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 _ (hr 3)
  rw [Nat.ble_eq.mpr m23, Bool.not_true, Bool.false_or] at h4
  have h5 := List.all_eq_true.mp h4 _ (hr 4)
  rw [Nat.ble_eq.mpr m34, Bool.not_true, Bool.false_or] at h5
  -- now h5 : !((beq ... 14 && ble ... 9)) || firsts14.contains (...) = true
  have h6 : (lsize (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 0)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 1)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 2)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 3)).beq 14 = true := by
    rw [e0, e1, e2, e3]; exact Nat.beq_eq.mpr hs
  have h7 : (lcount (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 0)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 1)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 2)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 3)).ble 9 = true := by
    rw [e0, e1, e2, e3]; exact Nat.ble_eq.mpr hc
  simp only [h6, h7] at h5
  simp only [Bool.true_and, Bool.not_true, Bool.false_or] at h5
  rw [e0, e1, e2, e3] at h5
  exact List.contains_iff_mem.mp h5

/-- 16c2 -/
theorem exists_start14 (A : Finset (Fin 5 × Fin 4)) (h14 : A.card = 14) (h9 : (rects A).card ≤ 9) :
    ∃ τ σ, check2 (info (mv τ σ A)).2.1 (avoid (info (mv τ σ A)).1 14) = true := by
  obtain ⟨τ0, hmono⟩ := exists_sorted A
  have hc14' : (rects (mv τ0 1 A)).card ≤ 9 := by
    rw [card_rects_mv]
    exact h9
  have hf : (cm (mv τ0 1 A) 0, cm (mv τ0 1 A) 1, cm (mv τ0 1 A) 2, cm (mv τ0 1 A) 3) ∈ firsts14 :=
    sorted_first14 _ hmono ((card_mv τ0 1 A).trans h14) hc14'
  obtain ⟨s, hs, σ, τ, h⟩ := firsts14_perm _ hf
  have layOf_f : layOf (cm (mv τ0 1 A) 0) (cm (mv τ0 1 A) 1) (cm (mv τ0 1 A) 2) (cm (mv τ0 1 A) 3) = mv τ0 1 A :=
    layOf_cm _
  have key : mv τ σ (mv τ0 1 A) = layOf s.1 s.2.1 s.2.2.1 s.2.2.2 := by
    ext ⟨x, y⟩
    rw [mem_mv]
    rw [← h x y, layOf_f]
  have hs' := start14_cols s hs
  obtain ⟨a, b, c, d⟩ := s
  simp only at hs'
  generalize layOf a b c d = X at key hs' ⊢
  use τ.trans τ0, σ.trans 1
  rw [← mv_mv, key]
  -- goal : check2 (info X).2.1 (avoid (info X).1 14) = true
  simp only [Prod.mk.injEq] at hs'
  obtain ⟨h0, h1, h2, h3⟩ := hs'
  simp only [info, h0, h1, h2, h3]
  exact start14_check (a, b, c, d) hs

/-- 16d1 -/
theorem six_numbers (n r : Fin 6 → ℕ) (hr : ∀ i, r i < 200) (h2 : ∀ i j, i ≠ j → n i + n j ≤ 30)
    (h4 : ∀ i, 14 ≤ n i) (h : ∑ i, n i = 86) :
    ∃ π : Equiv.Perm (Fin 6), (n (π 2) = 14 ∧ n (π 3) = 14 ∧ n (π 4) = 14 ∧ n (π 5) = 14) ∧
      (r (π 2) ≤ r (π 3) ∧ r (π 2) ≤ r (π 4) ∧ r (π 2) ≤ r (π 5)) ∧
      ((n (π 0) = 15 ∧ n (π 1) = 15 ∧ r (π 0) ≤ r (π 1)) ∨ (n (π 0) = 16 ∧ n (π 1) = 14 ∧ r (π 1) ≤ r (π 2))) := by
  classical
  let κ : Fin 6 → ℕ := fun i => 200 * (30 - n i) + r i
  have hle : ∀ i, n i ≤ 30 := by
    intro i
    obtain ⟨j, hij⟩ : ∃ j : Fin 6, i ≠ j := by
      refine ⟨⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩, ?_⟩
      intro hEq
      have hv : ((i.val + 1) % 6 : ℕ) = i.val := (congrArg Fin.val hEq).symm
      omega
    exact Nat.le_of_not_lt fun hgt => by
      have := h2 i j hij
      omega
  set π := Tuple.sort κ with hπdef
  have mono := Tuple.monotone_sort κ
  have o0 : κ (π 0) ≤ κ (π 1) := mono (by decide)
  have o1 : κ (π 1) ≤ κ (π 2) := mono (by decide)
  have o2 : κ (π 2) ≤ κ (π 3) := mono (by decide)
  have o3 : κ (π 3) ≤ κ (π 4) := mono (by decide)
  have o4 : κ (π 4) ≤ κ (π 5) := mono (by decide)
  have b0 := hle (π 0)
  have b1 := hle (π 1)
  have b2 := hle (π 2)
  have b3 := hle (π 3)
  have b4 := hle (π 4)
  have b5 := hle (π 5)
  have g0 := hr (π 0)
  have g1 := hr (π 1)
  have g2 := hr (π 2)
  have g3 := hr (π 3)
  have g4 := hr (π 4)
  have g5 := hr (π 5)
  have f0 := h4 (π 0)
  have f1 := h4 (π 1)
  have f2 := h4 (π 2)
  have f3 := h4 (π 3)
  have f4 := h4 (π 4)
  have f5 := h4 (π 5)
  -- distinctness of the six indices π 0, …, π 5: π is injective.
  have d01 : π 0 ≠ π 1 := fun hh => absurd (π.injective hh) (by decide)
  have d02 : π 0 ≠ π 2 := fun hh => absurd (π.injective hh) (by decide)
  have d03 : π 0 ≠ π 3 := fun hh => absurd (π.injective hh) (by decide)
  have d04 : π 0 ≠ π 4 := fun hh => absurd (π.injective hh) (by decide)
  have d05 : π 0 ≠ π 5 := fun hh => absurd (π.injective hh) (by decide)
  have d12 : π 1 ≠ π 2 := fun hh => absurd (π.injective hh) (by decide)
  have d13 : π 1 ≠ π 3 := fun hh => absurd (π.injective hh) (by decide)
  have d14 : π 1 ≠ π 4 := fun hh => absurd (π.injective hh) (by decide)
  have d15 : π 1 ≠ π 5 := fun hh => absurd (π.injective hh) (by decide)
  have d23 : π 2 ≠ π 3 := fun hh => absurd (π.injective hh) (by decide)
  have d24 : π 2 ≠ π 4 := fun hh => absurd (π.injective hh) (by decide)
  have d25 : π 2 ≠ π 5 := fun hh => absurd (π.injective hh) (by decide)
  have p01 : n (π 0) + n (π 1) ≤ 30 := h2 _ _ d01
  have p02 : n (π 0) + n (π 2) ≤ 30 := h2 _ _ d02
  have p03 : n (π 0) + n (π 3) ≤ 30 := h2 _ _ d03
  have p04 : n (π 0) + n (π 4) ≤ 30 := h2 _ _ d04
  have p05 : n (π 0) + n (π 5) ≤ 30 := h2 _ _ d05
  -- the sum over the permuted indices equals the original sum
  have sum86 : ∑ i : Fin 6, n (π i) = 86 := by
    rw [show (∑ i : Fin 6, n (π i)) = ∑ i : Fin 6, n i from π.sum_comp _ _ (fun x _ => Finset.mem_univ _)]
    exact h
  rw [Fin.sum_univ_six] at sum86
  simp only [κ] at o0 o1 o2 o3 o4 b0 b1 b2 b3 b4 b5 g0 g1 g2 g3 g4 g5 f0 f1 f2 f3 f4 f5 p01 p02 p03 p04 p05 sum86
  -- generalize every atom so omega sees plain linear arithmetic
  generalize hn0 : n (π 0) = a0 at o0 o1 b0 f0 p01 p02 p03 p04 p05 sum86
  generalize hn1 : n (π 1) = a1 at o0 o1 b1 f1 p01 sum86
  generalize hn2 : n (π 2) = a2 at o0 o1 o2 b2 f2 p02 sum86
  generalize hn3 : n (π 3) = a3 at o1 o2 o3 b3 f3 sum86
  generalize hn4 : n (π 4) = a4 at o2 o3 o4 b4 f4 sum86
  generalize hn5 : n (π 5) = a5 at o3 o4 b5 f5 sum86
  generalize hr0 : r (π 0) = q0 at o0 g0 sum86
  generalize hr1 : r (π 1) = q1 at o0 o1 g1 sum86
  generalize hr2 : r (π 2) = q2 at o1 o2 g2 sum86
  generalize hr3 : r (π 3) = q3 at o2 o3 g3 sum86
  generalize hr4 : r (π 4) = q4 at o3 o4 g4 sum86
  generalize hr5 : r (π 5) = q5 at o4 g5 sum86
  have key : (a2 = 14 ∧ a3 = 14 ∧ a4 = 14 ∧ a5 = 14) ∧
      (q2 ≤ q3 ∧ q2 ≤ q4 ∧ q2 ≤ q5) ∧
      ((a0 = 15 ∧ a1 = 15 ∧ q0 ≤ q1) ∨ (a0 = 16 ∧ a1 = 14 ∧ q1 ≤ q2)) := by
    have e2 : a2 = 14 := by omega
    have e3 : a3 = 14 := by omega
    have e4 : a4 = 14 := by omega
    have e5 : a5 = 14 := by omega
    rcases Nat.lt_or_ge (a1) 15 with hc | hc
    · have e1 : a1 = 14 := by omega
      have e0 : a0 = 16 := by omega
      exact ⟨⟨e2, e3, e4, e5⟩, ⟨by omega, by omega, by omega⟩,
        Or.inr ⟨e0, e1, by omega⟩⟩
    · have e1' : a1 = 15 := by omega
      have e0 : a0 = 15 := by omega
      exact ⟨⟨e2, e3, e4, e5⟩, ⟨by omega, by omega, by omega⟩,
        Or.inl ⟨e0, e1', by omega⟩⟩
  refine ⟨π, ?_⟩
  simp only [hn0, hn1, hn2, hn3, hn4, hn5, hr0, hr1, hr2, hr3, hr4, hr5]
  exact key

/-- 16d2 -/
theorem six_ge (L : Fin 6 → Finset (Fin 5 × Fin 4)) (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j)))
    (h : ∑ k, (L k).card = 86) (i : Fin 6) : 14 ≤ (L i).card := by
  have this := lim_layers lim_5_4_5 (fun k => L (i.succAbove k)) (by
    intro a b hab
    exact hL _ _ (fun hh => hab (Fin.succAbove_right_injective hh)))
  rw [Fin.sum_univ_succAbove _ i] at h
  omega

/-- 16d3: `sum_rects_layers` for any number of layers. -/
theorem sum_rects_any {c : ℕ} (L : Fin c → Finset (Fin 5 × Fin 4)) (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j))) :
    ∑ k, (rects (L k)).card ≤ 60 := by
  have hnb : ¬ HasBox3 (ofLay L) := by
    intro hb
    obtain ⟨k, k', hkk', R, hR1, hR2⟩ := exists_common_of_hasBox3 _ hb
    rw [lay_ofLay] at hR1 hR2
    have hd : ∀ (w : Finset (Fin 5) × Finset (Fin 4)), w ∈ rects (L k) → ¬(w ∈ rects (L k')) :=
      Finset.disjoint_left.mp (hL k k' (ne_of_lt hkk'))
    exact absurd hR2 (hd R hR1)
  have hle := sum_rects_le (ofLay L) hnb
  simp only [lay_ofLay] at hle
  exact hle.trans (by decide)

/-- 16e1: sizes 15, 15, 14, 14, 14, 14. -/
theorem no_six_A (M : Fin 6 → Finset (Fin 5 × Fin 4)) (hM : ∀ i j, i ≠ j → Disjoint (rects (M i)) (rects (M j)))
    (n0 : (M 0).card = 15) (n1 : (M 1).card = 15) (n3 : (M 3).card = 14) (n4 : (M 4).card = 14)
    (n5 : (M 5).card = 14) (r01 : (rects (M 0)).card ≤ (rects (M 1)).card) (r23 : (rects (M 2)).card ≤ (rects (M 3)).card)
    (r24 : (rects (M 2)).card ≤ (rects (M 4)).card) (r25 : (rects (M 2)).card ≤ (rects (M 5)).card)
    (hR : ∑ k, (rects (M k)).card ≤ 60) (hc : check2 (info (M 2)).2.1 (avoid (info (M 2)).1 14) = true) : False := by
  obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hc
  -- sizes of the other layers as info triples
  have s0 : (info (M 0)).2.2 = 15 := by rw [info_size]; exact n0
  have s1 : (info (M 1)).2.2 = 15 := by rw [info_size]; exact n1
  have s3 : (info (M 3)).2.2 = 14 := by rw [info_size]; exact n3
  have s4 : (info (M 4)).2.2 = 14 := by rw [info_size]; exact n4
  have s5 : (info (M 5)).2.2 = 14 := by rw [info_size]; exact n5
  -- disjointness in code form: all pairs among {0, 1, 3, 4, 5}
  have d01 : (info (M 0)).1 &&& (info (M 1)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d03 : (info (M 0)).1 &&& (info (M 3)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d04 : (info (M 0)).1 &&& (info (M 4)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d05 : (info (M 0)).1 &&& (info (M 5)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d13 : (info (M 1)).1 &&& (info (M 3)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d14 : (info (M 1)).1 &&& (info (M 4)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d15 : (info (M 1)).1 &&& (info (M 5)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d34 : (info (M 3)).1 &&& (info (M 4)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d35 : (info (M 3)).1 &&& (info (M 5)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d45 : (info (M 4)).1 &&& (info (M 5)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  -- rectangle counts in code form; rewrite the count hypotheses now, before use
  have c0 : (rects (M 0)).card = (info (M 0)).2.1 := (info_count _).symm
  have c1 : (rects (M 1)).card = (info (M 1)).2.1 := (info_count _).symm
  have c2 : (rects (M 2)).card = (info (M 2)).2.1 := (info_count _).symm
  have c3 : (rects (M 3)).card = (info (M 3)).2.1 := (info_count _).symm
  have c4 : (rects (M 4)).card = (info (M 4)).2.1 := (info_count _).symm
  have c5 : (rects (M 5)).card = (info (M 5)).2.1 := (info_count _).symm
  rw [Fin.sum_univ_six] at hR
  simp only [c0, c1, c2, c3, c4, c5] at hR r01 r23 r24 r25
  -- membership in the search lists
  have g3 : info (M 3) ∈ rest14 (info (M 2)).2.1 (avoid (info (M 2)).1 14) :=
    mem_rest14 _ _ _ (mem_avoid _ _ 14 (by omega) (info_disj _ _ (hM _ _ (by decide)))) s3 r23
  have g4 : info (M 4) ∈ rest14 (info (M 2)).2.1 (avoid (info (M 2)).1 14) :=
    mem_rest14 _ _ _ (mem_avoid _ _ 14 (by omega) (info_disj _ _ (hM _ _ (by decide)))) s4 r24
  have g5 : info (M 5) ∈ rest14 (info (M 2)).2.1 (avoid (info (M 2)).1 14) :=
    mem_rest14 _ _ _ (mem_avoid _ _ 14 (by omega) (info_disj _ _ (hM _ _ (by decide)))) s5 r25
  have b0 : info (M 0) ∈ big (avoid (info (M 2)).1 14) := by
    refine mem_big _ _ (mem_avoid _ _ 14 (by omega) (info_disj _ _ (hM _ _ (by decide)))) ?_
    rw [info_size]; exact Nat.le_of_eq n0.symm
  have b1 : info (M 1) ∈ big (avoid (info (M 2)).1 14) := by
    refine mem_big _ _ (mem_avoid _ _ 14 (by omega) (info_disj _ _ (hM _ _ (by decide)))) ?_
    rw [info_size]; exact Nat.le_of_eq n1.symm
  -- pairwise disjointness of the five code triples
  have hpw : [info (M 0), info (M 1), info (M 3), info (M 4), info (M 5)].Pairwise fun u v => u.1 &&& v.1 = 0 := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (by simp))))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> assumption
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> assumption
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact d45
  -- the bound p.2.1 + q.2.1 + 4 * r ≤ 60 from hR and the ordering facts
  have h60 : (info (M 0)).2.1 + (info (M 1)).2.1 + 4 * (info (M 2)).2.1 ≤ 60 := by omega
  exact stepA_sound _ _ _ hA _ _ _ _ _ b0 b1 g3 g4 g5 s0 s1 r01 h60 hpw

/-- 16e2: sizes 16, 14, 14, 14, 14, 14. -/
theorem no_six_B (M : Fin 6 → Finset (Fin 5 × Fin 4)) (hM : ∀ i j, i ≠ j → Disjoint (rects (M i)) (rects (M j)))
    (n0 : (M 0).card = 16) (n2 : (M 2).card = 14) (n3 : (M 3).card = 14) (n4 : (M 4).card = 14)
    (n5 : (M 5).card = 14) (r12 : (rects (M 1)).card ≤ (rects (M 2)).card) (r13 : (rects (M 1)).card ≤ (rects (M 3)).card)
    (r14 : (rects (M 1)).card ≤ (rects (M 4)).card) (r15 : (rects (M 1)).card ≤ (rects (M 5)).card)
    (hR : ∑ k, (rects (M k)).card ≤ 60) (hc : check2 (info (M 1)).2.1 (avoid (info (M 1)).1 14) = true) : False := by
  obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hc
  have s0 : (info (M 0)).2.2 = 16 := by rw [info_size]; exact n0
  have s2 : (info (M 2)).2.2 = 14 := by rw [info_size]; exact n2
  have s3 : (info (M 3)).2.2 = 14 := by rw [info_size]; exact n3
  have s4 : (info (M 4)).2.2 = 14 := by rw [info_size]; exact n4
  have s5 : (info (M 5)).2.2 = 14 := by rw [info_size]; exact n5
  have d02 : (info (M 0)).1 &&& (info (M 2)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d03 : (info (M 0)).1 &&& (info (M 3)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d04 : (info (M 0)).1 &&& (info (M 4)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d05 : (info (M 0)).1 &&& (info (M 5)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d23 : (info (M 2)).1 &&& (info (M 3)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d24 : (info (M 2)).1 &&& (info (M 4)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d25 : (info (M 2)).1 &&& (info (M 5)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d34 : (info (M 3)).1 &&& (info (M 4)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d35 : (info (M 3)).1 &&& (info (M 5)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have d45 : (info (M 4)).1 &&& (info (M 5)).1 = 0 := info_disj _ _ (hM _ _ (by decide))
  have c0 : (rects (M 0)).card = (info (M 0)).2.1 := (info_count _).symm
  have c1 : (rects (M 1)).card = (info (M 1)).2.1 := (info_count _).symm
  have c2 : (rects (M 2)).card = (info (M 2)).2.1 := (info_count _).symm
  have c3 : (rects (M 3)).card = (info (M 3)).2.1 := (info_count _).symm
  have c4 : (rects (M 4)).card = (info (M 4)).2.1 := (info_count _).symm
  have c5 : (rects (M 5)).card = (info (M 5)).2.1 := (info_count _).symm
  rw [Fin.sum_univ_six] at hR
  simp only [c0, c1, c2, c3, c4, c5] at hR r12 r13 r14 r15
  have g2 : info (M 2) ∈ rest14 (info (M 1)).2.1 (avoid (info (M 1)).1 14) :=
    mem_rest14 _ _ _ (mem_avoid _ _ 14 (by omega) (info_disj _ _ (hM _ _ (by decide)))) s2 r12
  have g3 : info (M 3) ∈ rest14 (info (M 1)).2.1 (avoid (info (M 1)).1 14) :=
    mem_rest14 _ _ _ (mem_avoid _ _ 14 (by omega) (info_disj _ _ (hM _ _ (by decide)))) s3 r13
  have g4 : info (M 4) ∈ rest14 (info (M 1)).2.1 (avoid (info (M 1)).1 14) :=
    mem_rest14 _ _ _ (mem_avoid _ _ 14 (by omega) (info_disj _ _ (hM _ _ (by decide)))) s4 r14
  have g5 : info (M 5) ∈ rest14 (info (M 1)).2.1 (avoid (info (M 1)).1 14) :=
    mem_rest14 _ _ _ (mem_avoid _ _ 14 (by omega) (info_disj _ _ (hM _ _ (by decide)))) s5 r15
  have b0 : info (M 0) ∈ big (avoid (info (M 1)).1 14) := by
    refine mem_big _ _ (mem_avoid _ _ 14 (by omega) (info_disj _ _ (hM _ _ (by decide)))) ?_
    rw [info_size]; omega
  have hpw : [info (M 0), info (M 2), info (M 3), info (M 4), info (M 5)].Pairwise fun u v => u.1 &&& v.1 = 0 := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (by simp))))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> assumption
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> assumption
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact d45
  have h60 : (info (M 0)).2.1 + 5 * (info (M 1)).2.1 ≤ 60 := by omega
  exact stepB_sound _ _ _ hB _ _ _ _ _ b0 g2 g3 g4 g5 s0 h60 hpw

/-- Helper: any two layers have at most 30 cells together. -/
theorem two_layers_any (L : Fin 6 → Finset (Fin 5 × Fin 4))
    (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j))) :
    ∀ i j, i ≠ j → (L i).card + (L j).card ≤ 30 := fun i j hij =>
  two_layers (L i) (L j) (hL i j hij)

/-- Helper: each layer has fewer than 200 rectangles. -/
theorem rects_lt_200 (L : Fin 6 → Finset (Fin 5 × Fin 4))
    (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j))) :
    ∀ i, (rects (L i)).card < 200 := fun i =>
  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (sum_rects_any L hL)).trans_lt (by decide)

/-- Case A arithmetic: with two head layers of 15 cells and ordered tail rects,
the first tail layer has at most 9 rectangles. -/
theorem tail_le9_A (L : Fin 6 → Finset (Fin 5 × Fin 4))
    (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j)))
    (π : Equiv.Perm (Fin 6))
    (c0 : (L (π 0)).card = 15) (c1 : (L (π 1)).card = 15)
    (q234 : (rects (L (π 2))).card ≤ (rects (L (π 3))).card ∧
      (rects (L (π 2))).card ≤ (rects (L (π 4))).card ∧
      (rects (L (π 2))).card ≤ (rects (L (π 5))).card) :
    (rects (L (π 2))).card ≤ 9 := by
  obtain ⟨q23, q24, q25⟩ := q234
  by_contra hbad
  push_neg at hbad
  have t2 : (rects (L (π 2))).card ≥ 10 := hbad
  have t3 : (rects (L (π 3))).card ≥ 10 := by omega
  have t4 : (rects (L (π 4))).card ≥ 10 := by omega
  have t5 : (rects (L (π 5))).card ≥ 10 := by omega
  have f0 : (rects (L (π 0))).card ≥ 12 := by
    have h15 := six_mul_card_54 (L (π 0))
    omega
  have f1 : (rects (L (π 1))).card ≥ 12 := by
    have h15 := six_mul_card_54 (L (π 1))
    omega
  have hre : ∑ i : Fin 6, (rects (L (π i))).card = ∑ i : Fin 6, (rects (L i)).card :=
    π.sum_comp (s := Finset.univ) (f := fun j => (rects (L j)).card)
      (fun _ _ => Finset.mem_univ _)
  have hR60 : ∑ k, (rects (L k)).card ≤ 60 := sum_rects_any L hL
  simp only [Fin.sum_univ_six] at hre hR60
  omega

/-- Case B arithmetic: with a head layer of 16 cells and tail rects ordered from slot 2,
the second slot's layer has at most 9 rectangles. -/
theorem tail_le9_B (L : Fin 6 → Finset (Fin 5 × Fin 4))
    (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j)))
    (π : Equiv.Perm (Fin 6))
    (c0' : (L (π 0)).card = 16)
    (r12 : (rects (L (π 1))).card ≤ (rects (L (π 2))).card)
    (q234 : (rects (L (π 2))).card ≤ (rects (L (π 3))).card ∧
      (rects (L (π 2))).card ≤ (rects (L (π 4))).card ∧
      (rects (L (π 2))).card ≤ (rects (L (π 5))).card) :
    (rects (L (π 1))).card ≤ 9 := by
  obtain ⟨q23, q24, q25⟩ := q234
  by_contra hbad
  push_neg at hbad
  have t1 : (rects (L (π 1))).card ≥ 10 := hbad
  have t2 : (rects (L (π 2))).card ≥ 10 := by omega
  have t3 : (rects (L (π 3))).card ≥ 10 := by omega
  have t4 : (rects (L (π 4))).card ≥ 10 := by omega
  have t5 : (rects (L (π 5))).card ≥ 10 := by omega
  have f0 : (rects (L (π 0))).card ≥ 18 := by
    have h16 := six_mul_card_54 (L (π 0))
    omega
  have hre : ∑ i : Fin 6, (rects (L (π i))).card = ∑ i : Fin 6, (rects (L i)).card :=
    π.sum_comp (s := Finset.univ) (f := fun j => (rects (L j)).card)
      (fun _ _ => Finset.mem_univ _)
  have hR60 : ∑ k, (rects (L k)).card ≤ 60 := sum_rects_any L hL
  simp only [Fin.sum_univ_six] at hre hR60
  omega

/-- 16f1 -/
theorem no_86 (L : Fin 6 → Finset (Fin 5 × Fin 4)) (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j)))
    (h : ∑ k, (L k).card = 86) : False := by
  obtain ⟨π, n2345, q234, c01⟩ := six_numbers (fun k => (L k).card)
    (fun k => (rects (L k)).card) (rects_lt_200 L hL) (two_layers_any L hL) (six_ge L hL h) h
  obtain ⟨n2, n3, n4, n5⟩ := n2345
  rcases c01 with ⟨c0, c1, r01⟩ | ⟨c0', c1', r12⟩
  · have hle9 : (rects (L (π 2))).card ≤ 9 := tail_le9_A L hL π c0 c1 q234
    obtain ⟨τ, σ, hc⟩ := exists_start14 (L (π 2)) n2 hle9
    let M' : Fin 6 → Finset (Fin 5 × Fin 4) := fun i => mv τ σ (L (π i))
    have hd : ∀ i j, i ≠ j → Disjoint (rects (M' i)) (rects (M' j)) := by
      intro i j hij
      exact disj_mv τ σ (L (π i)) (L (π j)) (hL _ _ (fun hh => hij (Equiv.injective π hh)))
    exact no_six_A M' hd
      (by rw [card_mv]; exact c0) (by rw [card_mv]; exact c1)
      (by rw [card_mv]; exact n3) (by rw [card_mv]; exact n4) (by rw [card_mv]; exact n5)
      (by rw [card_rects_mv, card_rects_mv]; exact r01)
      (by rw [card_rects_mv, card_rects_mv]; exact q234.1)
      (by rw [card_rects_mv, card_rects_mv]; exact q234.2.1)
      (by rw [card_rects_mv, card_rects_mv]; exact q234.2.2)
      (sum_rects_any _ hd) hc
  · have hle9 : (rects (L (π 1))).card ≤ 9 := tail_le9_B L hL π c0' r12 q234
    obtain ⟨τ, σ, hc⟩ := exists_start14 (L (π 1)) c1' hle9
    let M' : Fin 6 → Finset (Fin 5 × Fin 4) := fun i => mv τ σ (L (π i))
    have hd : ∀ i j, i ≠ j → Disjoint (rects (M' i)) (rects (M' j)) := by
      intro i j hij
      exact disj_mv τ σ (L (π i)) (L (π j)) (hL _ _ (fun hh => hij (Equiv.injective π hh)))
    exact no_six_B M' hd
      (by rw [card_mv]; exact c0') (by rw [card_mv]; exact n2)
      (by rw [card_mv]; exact n3) (by rw [card_mv]; exact n4) (by rw [card_mv]; exact n5)
      (by rw [card_rects_mv, card_rects_mv]; exact r12)
      (by rw [card_rects_mv, card_rects_mv]; have q := q234.1; omega)
      (by rw [card_rects_mv, card_rects_mv]; have q := q234.2.1; omega)
      (by rw [card_rects_mv, card_rects_mv]; have q := q234.2.2; omega)
      (sum_rects_any _ hd) hc

/-- 16f2 -/
theorem lim_5_4_6 : Lim 5 4 6 85 := by
  intro S hS
  by_contra hcontra
  simp only [not_le] at hcontra
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (by omega : 86 ≤ S.card)
  have hT : ¬ HasBox3 T := fun hbox => hS (HasBox3_of_subset hTsub hbox)
  exact no_86 (lay T) (fun i j hij => rects_disjoint T hT hij) ((card_eq_sum_lay T).symm.trans hTcard)

/-- 16f3 -/
theorem lim_4_5_6_85 : Lim 4 5 6 85 := lim_swap lim_5_4_6

/-- 16f4: and 85 is possible. -/
theorem sizes3_4_5_6 : IsGreatest (Sizes3 4 5 6) 85 := by
  obtain ⟨h1, h2, h3⟩ := check456
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_4_5_6_85 S hS

end TallBox.Mid
