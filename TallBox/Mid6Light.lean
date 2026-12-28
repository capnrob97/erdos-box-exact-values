import TallBox.Mid6S2a
import TallBox.Mid6LDefs

/-! Light check for `check1`. Written by Clyde.

The heavy check `step r (avoid v 13)` builds the full list `avoid v 13` (~9000-11000 layers),
which costs many gigabytes of kernel memory. The light version only ever builds lists derived
from `avoid v 15`, which has at most ~120 members:

* a layer used in the search must have exactly 15 cells and, for p, at least `r` rectangles;
  keep those, that is `lightA`;
* p ranges over `lightP` with the outer condition of `step`, q over `lightA` with the inner one.

The bridge: every member of `(avoid v 13).filter p-disj |>.filter q-disj` lies in
`avoid (v ||| p.1 ||| q.1) 13`. This is proved by inverting membership (`mem_avoid_cases`)
and rebuilding it (`avoid_mem_light`), using the six-pieces fact and OR-distributivity, with
no bit-level reasoning at all. -/

namespace TallBox.Mid

set_option Elab.async false

/-- The definitions `lightA`, `lightP`, `lightCheck1` and `lightPair` now live in
`TallBox.Mid6LDefs`, which imports only `TallBox.MidCore`; the per-p pieces import that file.
(`ℕ` is notation for `Nat`, so these are literally the same definitions.) -/

theorem pc_le5_all : ∀ x ∈ r32, pc x ≤ 5 := by decide +kernel

/-! ### Transfer lemma (Hint 2): noPair is monotone under sublists -/

/-- If `noPair` holds for `G`, it holds for every list whose members all lie in `G`. -/
theorem noPair_mono {H G : List (ℕ × ℕ × ℕ)} (hsub : ∀ x ∈ H, x ∈ G) :
    noPair G = true → noPair H = true := by
  intro hG
  simp only [noPair] at hG ⊢
  rw [List.all_eq_true] at hG ⊢
  intro b hb
  have hbG : b ∈ G.filter fun g => Nat.ble 14 g.2.2 :=
    List.mem_filter.mpr ⟨hsub b ((List.mem_filter.mp hb).1),
      (List.mem_filter.mp hb).2⟩
  have hall := hG b hbG
  rw [List.all_eq_true] at hall ⊢
  intro c hc
  exact hall c (hsub c hc)

/-! ### Membership inversion for `avoid` -/

theorem bif_true_of_mem {α : Type} {b : Bool} {l : List α} {x : α}
    (h : x ∈ (bif b then l else [])) : b = true := by
  cases b <;> simp_all

/-- If `x ∈ bif c then l else []` and `c = true`, then `x ∈ l`. -/
theorem mem_bif_true {α : Type} {c : Bool} {l : List α} {x : α}
    (hc : c = true) (h : x ∈ (bif c then l else [])) : x ∈ l := by
  subst hc; exact h

/-- Invert membership in `avoid`: extract the four columns and the six piece tests. -/
theorem mem_avoid_cases {v s : ℕ} {g : ℕ × ℕ × ℕ} (hg : g ∈ avoid v s) :
    ∃ a b c d, a ∈ r32 ∧ b ∈ r32 ∧ c ∈ r32 ∧ d ∈ r32 ∧
      g = (lcode a b c d, lcount a b c d, lsize a b c d) ∧
      s ≤ pc a + pc b + pc c + pc d ∧
      v &&& piece 0 (a &&& b) = 0 ∧ v &&& piece 1 (a &&& c) = 0 ∧
      v &&& piece 2 (b &&& c) = 0 ∧ v &&& piece 3 (a &&& d) = 0 ∧
      v &&& piece 4 (b &&& d) = 0 ∧ v &&& piece 5 (c &&& d) = 0 := by
  unfold avoid at hg
  obtain ⟨a, ha, hbif⟩ := List.mem_flatMap.mp hg
  have h1 : Nat.ble s (pc a + 15) = true := bif_true_of_mem hbif
  replace hbif := mem_bif_true h1 hbif
  obtain ⟨b, hb, hfbif⟩ := List.mem_flatMap.mp hbif
  -- b comes from the filter; split it into membership and predicate
  have hb2 : b ∈ r32 ∧ (Nat.ble s (pc a + pc b + 10) && Nat.beq (v &&& piece 0 (a &&& b)) 0) = true := by
    simpa [List.mem_filter] using hb
  obtain ⟨hbr, hbp⟩ := hb2
  have h2 : Nat.ble s (pc a + pc b + 10) = true ∧ Nat.beq (v &&& piece 0 (a &&& b)) 0 = true :=
    Bool.and_eq_true_iff.mp hbp
  obtain ⟨c, hc, hcfbif⟩ := List.mem_flatMap.mp hfbif
  have hc2 : c ∈ r32 ∧ (Nat.ble s (pc a + pc c + 10) && Nat.beq (v &&& piece 1 (a &&& c)) 0) = true := by
    simpa [List.mem_filter] using hc
  obtain ⟨hcr, hcp⟩ := hc2
  have h3 : Nat.ble s (pc a + pc c + 10) = true ∧ Nat.beq (v &&& piece 1 (a &&& c)) 0 = true :=
    Bool.and_eq_true_iff.mp hcp
  have h4 : (Nat.ble s (pc a + pc b + pc c + 5) && Nat.beq (v &&& piece 2 (b &&& c)) 0) = true :=
    bif_true_of_mem hcfbif
  replace hcfbif := mem_bif_true h4 hcfbif
  obtain ⟨d, hd, hfdbif⟩ := List.mem_flatMap.mp hcfbif
  have hd2 : d ∈ r32 ∧ (Nat.ble s (pc a + pc d + 10) && Nat.beq (v &&& piece 3 (a &&& d)) 0) = true := by
    simpa [List.mem_filter] using hd
  obtain ⟨hdr, hdp⟩ := hd2
  have h5 : Nat.ble s (pc a + pc d + 10) = true ∧ Nat.beq (v &&& piece 3 (a &&& d)) 0 = true :=
    Bool.and_eq_true_iff.mp hdp
  have h6 : (Nat.ble s (lsize a b c d) && (Nat.beq (v &&& piece 4 (b &&& d)) 0 &&
      Nat.beq (v &&& piece 5 (c &&& d)) 0)) = true := bif_true_of_mem hfdbif
  have h6a : Nat.ble s (lsize a b c d) = true := (Bool.and_eq_true_iff.mp h6).1
  have h6b : (Nat.beq (v &&& piece 4 (b &&& d)) 0 && Nat.beq (v &&& piece 5 (c &&& d)) 0) = true :=
    (Bool.and_eq_true_iff.mp h6).2
  have h6c : Nat.beq (v &&& piece 4 (b &&& d)) 0 = true := (Bool.and_eq_true_iff.mp h6b).1
  have h6d : Nat.beq (v &&& piece 5 (c &&& d)) 0 = true := (Bool.and_eq_true_iff.mp h6b).2
  replace hfdbif := mem_bif_true h6 hfdbif
  have hge : g = (lcode a b c d, lcount a b c d, lsize a b c d) := List.mem_singleton.mp hfdbif
  have hs : s ≤ pc a + pc b + pc c + pc d :=
    Nat.ble_eq.mp h6a
  exact ⟨a, b, c, d, ha, hbr, hcr, hdr, hge, hs,
    Nat.beq_eq.mp h2.2, Nat.beq_eq.mp h3.2, Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h4).2,
    Nat.beq_eq.mp h5.2, Nat.beq_eq.mp h6c, Nat.beq_eq.mp h6d⟩

/-! ### The six-pieces fact via OR distributivity -/

/-- `&&&` distributes through the six-place OR of `lcode`. -/
theorem and_lcode_distrib {m a b c d : ℕ} :
    m &&& lcode a b c d = (m &&& piece 0 (a &&& b)) ||| ((m &&& piece 1 (a &&& c)) |||
      ((m &&& piece 2 (b &&& c)) ||| ((m &&& piece 3 (a &&& d)) |||
        ((m &&& piece 4 (b &&& d)) ||| (m &&& piece 5 (c &&& d)))))) := by
  simp only [lcode]
  rw [Nat.and_or_distrib_left, Nat.and_or_distrib_left, Nat.and_or_distrib_left,
      Nat.and_or_distrib_left, Nat.and_or_distrib_left]

/-- The six-pieces fact: a mask misses the whole lcode iff it misses each of the six pieces. -/
theorem and_lcode_eq_zero_iff {m a b c d : ℕ} : m &&& lcode a b c d = 0 ↔
    m &&& piece 0 (a &&& b) = 0 ∧ m &&& piece 1 (a &&& c) = 0 ∧ m &&& piece 2 (b &&& c) = 0 ∧
      m &&& piece 3 (a &&& d) = 0 ∧ m &&& piece 4 (b &&& d) = 0 ∧ m &&& piece 5 (c &&& d) = 0 := by
  constructor
  · intro h
    rw [and_lcode_distrib] at h
    obtain ⟨h0, h⟩ := Nat.or_eq_zero_iff.mp h
    obtain ⟨h1, h⟩ := Nat.or_eq_zero_iff.mp h
    obtain ⟨h2, h⟩ := Nat.or_eq_zero_iff.mp h
    obtain ⟨h3, h⟩ := Nat.or_eq_zero_iff.mp h
    obtain ⟨h4, h5⟩ := Nat.or_eq_zero_iff.mp h
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    rw [and_lcode_distrib]
    exact Nat.or_eq_zero_iff.mpr
      ⟨h0, Nat.or_eq_zero_iff.mpr
        ⟨h1, Nat.or_eq_zero_iff.mpr
          ⟨h2, Nat.or_eq_zero_iff.mpr
            ⟨h3, Nat.or_eq_zero_iff.mpr ⟨h4, h5⟩⟩⟩⟩⟩

/-- A mask OR-ed with two more masks misses a number iff all three miss it. -/
theorem and_three_or_eq_zero {m n k x : ℕ} :
    (m ||| n ||| k) &&& x = 0 ↔ m &&& x = 0 ∧ n &&& x = 0 ∧ k &&& x = 0 := by
  have h1 : ((m ||| n) ||| k) &&& x = ((m &&& x) ||| (n &&& x)) ||| (k &&& x) := by
    rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right]
  rw [h1, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff]
  exact and_assoc

/-- From the six piece tests against `v`, `p` and `q`, get them against `v ||| p ||| q`. -/
theorem pieces_or_eq_zero {v m n x i : ℕ}
    (hv : v &&& piece i x = 0) (hm : m &&& piece i x = 0) (hn : n &&& piece i x = 0) :
    (v ||| m ||| n) &&& piece i x = 0 :=
  and_three_or_eq_zero.mpr ⟨hv, hm, hn⟩

/-! ### Rebuilding membership in `avoid` -/

/-- Membership in a bif: if the guard is true and `x ∈ l`, then `x ∈ bif c then l else []`. -/
theorem mem_bif_of_true {α : Type} {c : Bool} {l : List α} {x : α}
    (hc : c = true) (hx : x ∈ l) : x ∈ (bif c then l else []) := by
  subst hc; exact hx

/-- Rebuild membership in `avoid` from the four columns, the size bound and the six piece tests.
This is a self-contained copy of the reconstruction in `TallBox/Mid6.lean`, so that this file
does not have to import it (that would pull in the heavy `Mid6Fin`). -/
theorem avoid_mem_light (v s a b c d : ℕ) (ha : a ∈ r32) (hb : b ∈ r32) (hc : c ∈ r32)
    (hd : d ∈ r32) (hs : s ≤ pc a + pc b + pc c + pc d)
    (h0 : v &&& piece 0 (a &&& b) = 0) (h1 : v &&& piece 1 (a &&& c) = 0)
    (h2 : v &&& piece 2 (b &&& c) = 0) (h3 : v &&& piece 3 (a &&& d) = 0)
    (h4 : v &&& piece 4 (b &&& d) = 0) (h5 : v &&& piece 5 (c &&& d) = 0) :
    (lcode a b c d, lcount a b c d, lsize a b c d) ∈ avoid v s := by
  have ka : pc a ≤ 5 := pc_le5_all a ha
  have kb : pc b ≤ 5 := pc_le5_all b hb
  have kc : pc c ≤ 5 := pc_le5_all c hc
  have kd : pc d ≤ 5 := pc_le5_all d hd
  unfold avoid
  refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
  · refine mem_bif_of_true ?_ ?_
    · exact Nat.ble_eq.mpr (by omega)
    · refine List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, ?_⟩
      · exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (by omega), Nat.beq_eq.mpr h0⟩
      · refine List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, ?_⟩
        · exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (by omega), Nat.beq_eq.mpr h1⟩
        · refine mem_bif_of_true ?_ ?_
          · exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (by omega), Nat.beq_eq.mpr h2⟩
          · refine List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, ?_⟩
            · exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (by omega), Nat.beq_eq.mpr h3⟩
            · refine mem_bif_of_true ?_ (List.mem_singleton.mpr rfl)
              exact Bool.and_eq_true_iff.mpr
                ⟨Nat.ble_eq.mpr hs, Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr h4, Nat.beq_eq.mpr h5⟩⟩

/-! ### Bridge: the light check implies the heavy step check -/

theorem step_of_lightCheck1 {v r : ℕ} (hl : lightCheck1 v r = true) :
    step r (avoid v 13) = true := by
  unfold lightCheck1 at hl
  rw [List.all_eq_true] at hl
  rw [step, List.all_eq_true]
  intro p hp
  obtain ⟨hpL, hpc⟩ := List.mem_filter.mp hp
  have hpc' : (Nat.beq p.2.2 15 && (Nat.ble r p.2.1 && Nat.ble (r + 2 * p.2.1) 44)) = true := by
    simpa using hpc
  obtain ⟨hszp, hrp⟩ := Bool.and_eq_true_iff.mp hpc'
  obtain ⟨hrp1, hrp2⟩ := Bool.and_eq_true_iff.mp hrp
  -- p ∈ avoid v 15 (rebuild with s = 15; size of p is 15)
  have hp15 : p ∈ avoid v 15 := by
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl, hspp, h0, h1, h2, h3, h4, h5⟩ := mem_avoid_cases hpL
    refine avoid_mem_light v 15 a b c d ha hb hc hd ?_ h0 h1 h2 h3 h4 h5
    have hsz : lsize a b c d = 15 := Nat.beq_eq.mp hszp
    rw [lsize] at hsz
    omega
  -- p ∈ lightP v r (outer condition is exactly hrp; count bound from hrp1)
  have hpL' : p ∈ lightP v r := by
    unfold lightP lightA
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp15, Bool.and_eq_true_iff.mpr
      ⟨hszp, hrp1⟩⟩, hrp⟩
  have hall_p := hl p hpL'
  rw [List.all_eq_true] at hall_p ⊢
  intro q hq
  obtain ⟨hqL, hqc⟩ := List.mem_filter.mp hq
  have hqc' : (Nat.beq q.2.2 15 && (Nat.ble p.2.1 q.2.1 && (Nat.ble (r + p.2.1 + q.2.1) 44 &&
      Nat.beq (p.1 &&& q.1) 0))) = true := by simpa using hqc
  obtain ⟨hszq, hqrest⟩ := Bool.and_eq_true_iff.mp hqc'
  obtain ⟨hqle, hqrest2⟩ := Bool.and_eq_true_iff.mp hqrest
  obtain ⟨hrpq, hdisc⟩ := Bool.and_eq_true_iff.mp hqrest2
  -- q ∈ avoid v 15
  have hq15 : q ∈ avoid v 15 := by
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl, hsqq, g0, g1, g2, g3, g4, g5⟩ := mem_avoid_cases hqL
    refine avoid_mem_light v 15 a b c d ha hb hc hd ?_ g0 g1 g2 g3 g4 g5
    have hsz : lsize a b c d = 15 := Nat.beq_eq.mp hszq
    rw [lsize] at hsz
    omega
  -- q ∈ lightA v r: size 15 and count ≥ p.count ≥ r (hrp1 : r ≤ p.2.1, hqle : p.2.1 ≤ q.2.1)
  have hqL' : q ∈ (lightA v r).filter fun q => Nat.ble p.2.1 q.2.1 && (Nat.ble (r + p.2.1 + q.2.1) 44 &&
      Nat.beq (p.1 &&& q.1) 0) := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hq15, Bool.and_eq_true_iff.mpr
      ⟨hszq, ?_⟩⟩, hqrest⟩
    exact Nat.ble_eq.mpr (Nat.le_trans (Nat.ble_eq.mp hrp1) (Nat.ble_eq.mp hqle))
  -- Transfer: every x step tests lies in avoid (v ||| p.1 ||| q.1) 13
  refine noPair_mono ?_ (hall_p q hqL')
  intro x hx
  obtain ⟨hx1, hqdisj_bool⟩ := List.mem_filter.mp hx
  obtain ⟨hxp, hdisj1⟩ := List.mem_filter.mp hx1
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl, hsx, w0, w1, w2, w3, w4, w5⟩ := mem_avoid_cases hxp
  -- p and q are disjoint from x's lcode piecewise (via the two filter conditions)
  have hpz : p.1 &&& lcode a b c d = 0 := Nat.beq_eq.mp hdisj1
  have hqz : q.1 &&& lcode a b c d = 0 := Nat.beq_eq.mp hqdisj_bool
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := and_lcode_eq_zero_iff.mp hpz
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := and_lcode_eq_zero_iff.mp hqz
  refine avoid_mem_light (v ||| p.1 ||| q.1) 13 a b c d ha hb hc hd hsx
    (pieces_or_eq_zero w0 p0 q0) (pieces_or_eq_zero w1 p1 q1)
    (pieces_or_eq_zero w2 p2 q2) (pieces_or_eq_zero w3 p3 q3)
    (pieces_or_eq_zero w4 p4 q4) (pieces_or_eq_zero w5 p5 q5)

/-! ### Splitting the light check by halves of `lightP` -/

theorem lightCheck1_eq_all_lightPair {v r : ℕ} :
    lightCheck1 v r = (lightP v r).all (lightPair v r) := rfl

/-- Splitting `lightP` into two halves: the check is true iff both halves pass. -/
theorem lightCheck1_split {v r : ℕ} (k : ℕ)
    (h1 : ((lightP v r).take k).all (lightPair v r) = true)
    (h2 : ((lightP v r).drop k).all (lightPair v r) = true) :
    lightCheck1 v r = true := by
  rw [lightCheck1_eq_all_lightPair, ← List.take_append_drop k (lightP v r), List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩

end TallBox.Mid
