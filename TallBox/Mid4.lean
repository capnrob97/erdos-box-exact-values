import TallBox.Mid4Fin

/-! Steps for the 4 × 4 × 7 block. Statements by Claude, proofs by Clyde. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- 12a -/
theorem firstZero_some {c n i : ℕ} (hn : n ≤ 36) (h : firstZero c n = some i) :
    i < 36 ∧ c.testBit i = false := by
  induction n generalizing i with
  | zero => cases h
  | succ m ih =>
    have hn' : m ≤ 36 := by omega
    by_cases hb : c.testBit (36 - (m + 1)) <;> simp only [firstZero, hb] at h
    · exact ih hn' h
    · injection h with h2
      subst h2
      refine ⟨by omega, ?_⟩
      cases Nat.testBit (36 - (m + 1)) c <;> simp_all

/-- helper: `¬ x ≤ y` turns `(x).ble y` into `false`. -/
private theorem ble_false_of_not_le {x y : ℕ} (h : ¬ x ≤ y) : (x).ble y = false := by
  rw [Bool.eq_false_iff]
  intro ht
  exact absurd (Nat.ble_eq.mp ht) h

/-- helper: a disjunction with `false` on the left is just the right side. -/
private theorem false_or_eq_right {b : Bool} (h : (false || b) = true) : b = true := by
  cases b <;> simp_all


/-- 12b: the search is correct. `T` is a list of layers, each given by its code and its number of
rectangles. -/
theorem search_sound (n c k : ℕ) (L T : List (ℕ × ℕ)) (h : search n c k L = true)
    (hlen : T.length = n) (hL : ∀ a ∈ T, a ∈ L) (h6 : ∀ a ∈ T, a.2 ≤ 6)
    (hd : T.Pairwise fun a b => a.1 &&& b.1 = 0) (hk : (T.map Prod.snd).sum = k) :
    ∃ i < 36, c.testBit i = false ∧ ∀ a ∈ T, a.1.testBit i = false := by
  revert c k L T h hlen hL h6 hd hk
  induction n with
  | zero =>
    intro c k L T h _hlen hL h6 hd hk
    cases T with
    | nil =>
      have hz : (firstZero c 36).isSome = true := h
      cases hfz : firstZero c 36 with
      | none => rw [hfz] at hz; cases hz
      | some i =>
        rcases firstZero_some (by omega) hfz with ⟨hi, hc⟩
        exact ⟨i, hi, hc, by simp⟩
    | cons x xs =>
      rw [List.length_cons] at _hlen
      omega
  | succ m ih =>
    intro c k L T h _hlen hL h6 hd hk
    cases hfz : firstZero c 36 with
    | none =>
      have hstep : search (m + 1) c k L =
          match firstZero c 36 with
          | none => false
          | some i => Nat.ble (6 * (m + 1) + 1) k ||
              L.all fun a => bif a.1.testBit i then
                search m (c ||| a.1) (k - a.2)
                  (L.filter fun b => Nat.beq (a.1 &&& b.1) 0) else true := rfl
      rw [hstep, hfz] at h
      revert h
      intro h
      cases m <;> cases k <;> cases L <;> simp at h
    | some i =>
      rcases firstZero_some (by omega) hfz with ⟨hi, hc⟩
      by_cases hbig : 6 * (m + 1) + 1 ≤ k
      · -- impossible: T has m + 1 elements each of size at most 6
        have hsum := List.sum_le_card_nsmul (T.map Prod.snd) 6
          (fun x hx => by rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; exact h6 a ha)
        have hlen' : (T.map Prod.snd).length = m + 1 := by rw [List.length_map, _hlen]
        rw [hlen'] at hsum
        simp only [Nat.nsmul_eq_mul] at hsum
        omega
      · -- the big alternative is false, so the `all` part holds for every member of L
        have hble : (6 * (m + 1) + 1).ble k = false := ble_false_of_not_le hbig
        have hstep : search (m + 1) c k L =
            match firstZero c 36 with
            | none => false
            | some i => Nat.ble (6 * (m + 1) + 1) k ||
                L.all fun a => bif a.1.testBit i then
                  search m (c ||| a.1) (k - a.2)
                    (L.filter fun b => Nat.beq (a.1 &&& b.1) 0) else true := rfl
        simp only [hfz] at hstep
        rw [hstep, hble] at h
        simp only [Bool.false_or] at h
        -- Now h : ∀ a ∈ L, if a.1.testBit i then search m (c ||| a.1) (k - a.2) (L.filter …) else true
        by_cases hexists : ∃ a ∈ T, a.1.testBit i = true
        · -- pick a member with bit i set and recurse on T.erase a
          rcases hexists with ⟨a, haT, hbi⟩
          have hsearch : search m (c ||| a.1) (k - a.2)
              (L.filter fun b => Nat.beq (a.1 &&& b.1) 0) = true := by
            have halga := (List.all_eq_true.mp h) a (hL a haT)
            simpa [hbi] using halga
          -- pairwise on T.erase a via the permutation a :: erase ~ T
          have hpwcons : (a :: T.erase a).Pairwise fun x y => x.1 &&& y.1 = 0 :=
            ((List.Perm.pairwise_iff
                (fun hxy => by rw [← Nat.land_comm]; exact hxy)
                (List.perm_cons_erase haT |>.symm)).mpr hd)
          have hpwE : (T.erase a).Pairwise fun x y => x.1 &&& y.1 = 0 :=
            (List.pairwise_cons.mp hpwcons).2
          -- disjointness of each erased member from a, for the filter condition
          have hLE : ∀ b ∈ T.erase a, Nat.beq (a.1 &&& b.1) 0 = true := by
            intro b hbE
            rw [(List.pairwise_cons.mp hpwcons).1 b hbE]
            rfl
          -- length
          have hlenE : (T.erase a).length = m := by
            simp [haT]
            omega
          -- sum gap: T ~ a :: erase, so the sums agree
          have hsumeq : ((a :: T.erase a).map Prod.snd).sum = (T.map Prod.snd).sum := by
            have hperm : List.Perm (T.map Prod.snd) ((a :: T.erase a).map Prod.snd) :=
              List.Perm.map Prod.snd (List.perm_cons_erase haT)
            exact hperm.sum_eq.symm
          simp only [List.map_cons, List.sum_cons] at hsumeq
          have hkE : ((T.erase a).map Prod.snd).sum = k - a.2 := by omega
          obtain ⟨j, hj36, hcj, hall⟩ := ih (c ||| a.1) (k - a.2)
            (L.filter fun b => Nat.beq (a.1 &&& b.1) 0) (T.erase a) hsearch hlenE
            (fun b hbE => List.mem_filter.mpr ⟨hL b (List.mem_of_mem_erase hbE), hLE b hbE⟩)
            (fun b hbE => h6 b (List.mem_of_mem_erase hbE)) hpwE hkE
          refine ⟨j, hj36, ?_, ?_⟩
          · -- bit j of c ||| a.1 is false, so the bits of c and a.1 are false
            have hco : (c.testBit j || a.1.testBit j) = false := by rwa [← Nat.testBit_or]
            exact (Bool.or_eq_false_iff.mp hco).1
          · -- x ∈ T, hence x ∈ a :: erase
            intro x hxT
            have hxcons : x ∈ a :: T.erase a := by
              by_cases hxa : x = a
              · subst hxa; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hxa).mpr hxT)
            rcases List.mem_cons.mp hxcons with hxa' | hxe
            · -- x = a: its code bit is zero because the or is false
              rw [hxa']
              have hco : (c.testBit j || a.1.testBit j) = false := by rwa [← Nat.testBit_or]
              exact (Bool.or_eq_false_iff.mp hco).2
            · -- x ∈ T.erase a: the induction hypothesis applies
              exact hall x hxe
        · -- no member has bit i set, so i itself is the answer
          refine ⟨i, hi, hc, fun a ha => Bool.eq_false_iff.mpr ?_⟩
          intro hb
          exact hexists ⟨a, ha, hb⟩

/-- 12c -/
theorem code_testBit (m : ℕ) (l : List ℕ) (i : ℕ) :
    (code m l).testBit i = true ↔ ∃ v, l[i]? = some v ∧ m &&& v = v := by
  have hz0 (x : ℕ) : (2 * x).testBit 0 = false := by
    rw [Nat.testBit_zero]
    have h : (2 * x) % 2 = 0 := by omega
    simp only [h]; rfl
  have hz1 (x : ℕ) : (2 * x + 1).testBit 0 = true := by
    rw [Nat.testBit_zero]
    have h : (2 * x + 1) % 2 = 1 := by omega
    simp only [h]; rfl
  induction l generalizing i with
  | nil =>
    have h0 : code m [] = 0 := rfl
    rw [h0]
    constructor
    · intro hb
      have h0' : ¬(0 : ℕ).testBit i = true := by
        rw [Nat.zero_testBit]
        intro h; cases h
      exact absurd hb h0'
    · rintro ⟨v, hw, -⟩; cases hw
  | cons v l ih =>
    by_cases hb : m &&& v = v
    · have hbe : Nat.beq (m &&& v) v = true := by
        rw [Nat.beq_eq]; exact hb
      rw [show code m (v :: l) = 2 * code m l + 1 from by simp [code, hbe]]
      cases i with
      | zero =>
        show (2 * code m l + 1).testBit 0 = true ↔ ∃ w, (v :: l)[0]? = some w ∧ m &&& w = w
        rw [hz1, List.getElem?_cons_zero]
        constructor
        · intro _; exact ⟨v, rfl, hb⟩
        · exact fun _ => rfl
      | succ i =>
        show (2 * code m l + 1).testBit (i + 1) = true ↔ ∃ w, (v :: l)[i + 1]? = some w ∧ m &&& w = w
        rw [Nat.testBit_add_one]
        have hd : (2 * code m l + 1) / 2 = code m l := by omega
        rw [hd, List.getElem?_cons_succ]
        exact ih i
    · have hbef : Nat.beq (m &&& v) v = false := by
        cases hbe : Nat.beq (m &&& v) v
        · rfl
        · exfalso; rw [Nat.beq_eq] at hbe; exact hb hbe
      rw [show code m (v :: l) = 2 * code m l from by simp [code, hbef]]
      cases i with
      | zero =>
        show (2 * code m l).testBit 0 = true ↔ ∃ w, (v :: l)[0]? = some w ∧ m &&& w = w
        rw [hz0]
        constructor
        · intro hcon; exact absurd hcon (by decide)
        · rintro ⟨w, hw, hwm⟩
          rw [List.getElem?_cons_zero] at hw
          cases hw
          exact absurd hwm hb
      | succ i =>
        show (2 * code m l).testBit (i + 1) = true ↔ ∃ w, (v :: l)[i + 1]? = some w ∧ m &&& w = w
        rw [Nat.testBit_add_one]
        have hd : (2 * code m l) / 2 = code m l := by omega
        rw [hd, List.getElem?_cons_succ]
        exact ih i

/-- 12d1 -/
theorem land_eq_iff (m v : ℕ) : m &&& v = v ↔ ∀ j, v.testBit j = true → m.testBit j = true := by
  constructor
  · intro h j hj
    have hb := congrArg (fun x => x.testBit j) h
    rw [Nat.testBit_and, hj] at hb
    cases hm : m.testBit j <;> simp_all
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : v.testBit j = true
    · have hmt := h j hj
      cases hm : m.testBit j <;> simp_all
    · have hvf : v.testBit j = false := Bool.eq_false_iff.mpr hj
      rw [hvf, Bool.and_false]

/-- 12d -/
theorem mem_rects_iff (m : ℕ) (r : (ℕ × ℕ) × (ℕ × ℕ)) (hr : r ∈ rectList) :
    toRect r ∈ rects (layerSet 4 4 m) ↔ m &&& cornerMask r = cornerMask r := by
  have hlt := cornerMask_lt r hr
  have hmem : toRect r ∈ rects (layerSet 4 4 m) ↔ (toRect r).1 ×ˢ (toRect r).2 ⊆ layerSet 4 4 m := by
    rw [rects, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨toRect_mem r hr, h⟩⟩
  rw [hmem, land_eq_iff]
  constructor
  · intro h j hj
    have hj16 : j < 16 := by
      by_contra hc
      have hf : (cornerMask r).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt
          (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hc)))
      rw [hj] at hf
      exact Bool.noConfusion hf
    have hx : j / 4 < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hy : j % 4 < 4 := Nat.mod_lt _ (by decide)
    have hidx : 4 * (j / 4) + j % 4 = j := by omega
    have hj' : (cornerMask r).testBit (4 * ↑(⟨j / 4, hx⟩ : Fin 4) + ↑(⟨j % 4, hy⟩ : Fin 4)) = true := by
      have := hj
      rw [← hidx] at this
      exact this
    obtain ⟨h1, h2⟩ := (cornerMask_bit r hr ⟨j / 4, hx⟩ ⟨j % 4, hy⟩).mp hj'
    have hcell : ((⟨j / 4, hx⟩ : Fin 4), (⟨j % 4, hy⟩ : Fin 4)) ∈ (toRect r).1 ×ˢ (toRect r).2 :=
      Finset.mem_product.mpr ⟨h1, h2⟩
    have hbit : m.testBit (4 * (j / 4) + j % 4) = true := by
      simpa [layerSet] using h hcell
    rwa [hidx] at hbit
  · intro h s hs
    rw [Finset.mem_product] at hs
    obtain ⟨hx, hy⟩ := hs
    have hc : (cornerMask r).testBit (4 * ↑s.1 + ↑s.2) = true :=
      (cornerMask_bit r hr s.1 s.2).mpr ⟨hx, hy⟩
    simpa [layerSet] using h _ hc

/-- helper: the `bif` in `count`'s equation is an `if` on equality of naturals. -/
private theorem bif_beq_one (x y : ℕ) :
    (bif Nat.beq x y then (1 : ℕ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [Nat.beq_eq.mpr h, h]
  · have hf : Nat.beq x y = false := Bool.eq_false_iff.mpr fun ht => h (Nat.beq_eq.mp ht)
    simp [hf, h]

/-- 12e1 -/
theorem count_eq_length (m : ℕ) (l : List ℕ) :
    count m l = (l.filter fun v => m &&& v = v).length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have hbif : (bif Nat.beq (m &&& v) v then (1 : ℕ) else 0) = if m &&& v = v then 1 else 0 :=
      bif_beq_one _ _
    have hcons : count m (v :: l) = count m l + (bif Nat.beq (m &&& v) v then 1 else 0) := rfl
    rw [hcons, hbif, ih]
    by_cases h : m &&& v = v <;> simp [h, List.filter_cons]

/-- 12e2 -/
theorem rects_eq_toFinset (m : ℕ) : rects (layerSet 4 4 m) =
    ((rectList.filter fun r => m &&& cornerMask r = cornerMask r).map toRect).toFinset := by
  ext R
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · intro hR
    have hprod : R ∈ powersetCard 2 (univ : Finset (Fin 4)) ×ˢ
        powersetCard 2 (univ : Finset (Fin 4)) := by
      rw [rects, Finset.mem_filter] at hR
      exact hR.1
    obtain ⟨r, hr, hr'⟩ := rectList_ok.2.2.2 R hprod
    have hsub : R.1 ×ˢ R.2 ⊆ layerSet 4 4 m := by
      rw [rects, Finset.mem_filter] at hR
      exact hR.2
    have hmem : toRect r ∈ rects (layerSet 4 4 m) := by
      rw [rects, Finset.mem_filter]
      exact ⟨toRect_mem r hr, by rw [hr']; exact hsub⟩
    refine ⟨r, ?_, hr'⟩
    exact List.mem_filter.mpr ⟨hr, decide_eq_true ((mem_rects_iff m r hr).mp hmem)⟩
  · intro hR
    obtain ⟨r, hr, hr'⟩ := hR
    have hmf := List.mem_filter.mp hr
    have hprop : m &&& cornerMask r = cornerMask r := by
      by_cases hc : m &&& cornerMask r = cornerMask r
      · exact hc
      · exfalso
        have hf : decide (m &&& cornerMask r = cornerMask r) = false :=
          decide_eq_false_iff_not.mpr hc
        obtain ⟨-, hdec⟩ := hmf
        rw [hf] at hdec
        exact Bool.noConfusion hdec
    rw [← hr']
    exact (mem_rects_iff m r hmf.1).mpr hprop

/-- 12e -/
theorem count_eq (m : ℕ) : count m rectMasks = (rects (layerSet 4 4 m)).card := by
  have hmap : rectMasks = rectList.map cornerMask := rfl
  rw [count_eq_length, hmap]
  have hmove : ((rectList.map cornerMask).filter fun v => m &&& v = v).length
      = (rectList.filter fun r => m &&& cornerMask r = cornerMask r).length := by
    rw [List.filter_map, List.length_map]
    congr 1
  rw [hmove, rects_eq_toFinset]
  have hnodup : ((rectList.filter fun r => m &&& cornerMask r = cornerMask r).map toRect).Nodup :=
    List.Nodup.sublist (List.Sublist.map toRect List.filter_sublist) rectList_ok.2.1
  rw [List.toFinset_card_of_nodup hnodup, List.length_map]

/-- 12f1: bit `i` of the code tells whether rectangle `i` is filled. -/
theorem code_bit (m i : ℕ) : (code m rectMasks).testBit i = true ↔
    ∃ r, rectList[i]? = some r ∧ toRect r ∈ rects (layerSet 4 4 m) := by
  have hmap : rectMasks = rectList.map cornerMask := rfl
  rw [code_testBit m rectMasks i, hmap, List.getElem?_map]
  constructor
  · rintro ⟨v, hv, hm⟩
    obtain ⟨r, hr, hv'⟩ : ∃ r, rectList[i]? = some r ∧ cornerMask r = v := by
      cases h : rectList[i]? with
      | none =>
        rw [h] at hv
        exact absurd hv (by intro hc; cases hc)
      | some r =>
        refine ⟨r, rfl, ?_⟩
        rw [h] at hv
        simpa using hv
    exact ⟨r, hr, by
      rw [← hv'] at hm
      rwa [mem_rects_iff m r (List.mem_of_getElem? hr)]⟩
  · rintro ⟨r, hr, hR⟩
    refine ⟨cornerMask r, ?_, (mem_rects_iff m r (List.mem_of_getElem? hr)).mp hR⟩
    exact congrArg (Option.map cornerMask) hr

/-- 12f: layers without a common filled rectangle have disjoint codes. -/
theorem code_and_eq_zero (m m' : ℕ)
    (h : Disjoint (rects (layerSet 4 4 m)) (rects (layerSet 4 4 m'))) :
    code m rectMasks &&& code m' rectMasks = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hnot : ¬((code m rectMasks).testBit i = true ∧ (code m' rectMasks).testBit i = true) := by
    rintro ⟨hb, hb'⟩
    obtain ⟨r, hr, hR⟩ := (code_bit m i).mp hb
    obtain ⟨s, hs, hS⟩ := (code_bit m' i).mp hb'
    have hrs : r = s := by
      rw [hr] at hs
      exact Option.some.inj hs
    have hS' : toRect r ∈ rects (layerSet 4 4 m') := by
      rw [hrs]
      exact hS
    exact Finset.disjoint_left.mp h hR hS'
  rw [Nat.zero_testBit]
  cases ha : (code m rectMasks).testBit i with
  | false => rfl
  | true =>
    cases hb' : (code m' rectMasks).testBit i with
    | false => rfl
    | true => exact absurd ⟨ha, hb'⟩ hnot

/-- 12g1 -/
theorem le_choose_two_add_one (k : ℕ) : k ≤ k.choose 2 + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    omega

/-- 12g: in a layer that reaches the bound, every column has 2 or 3 cells. -/
theorem col_two_or_three (A : Finset (Fin 4 × Fin 4)) (h : 2 * A.card = (rects A).card + 18)
    (y : Fin 4) : (col A y).card = 2 ∨ (col A y).card = 3 := by
  classical
  -- Sum identities.
  have hsumk : ∑ z ∈ (univ : Finset (Fin 4)), (col A z).card = A.card := by
    rw [← card_eq_sum_col]
  have hsumd : ∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card =
      ∑ z ∈ (univ : Finset (Fin 4)), (col A z).card.choose 2 := sum_both_card_eq_sum_choose_col A
  have hrw : (rects A).card =
      ∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card.choose 2 :=
    card_rects_eq_sum_choose_both A
  -- Cardinality of the pair family.
  have hPC : (powersetCard 2 (univ : Finset (Fin 4))).card = 6 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  -- Inequality A: 2|A| ≤ ∑ d_P + 12.
  have hLeA : 2 * A.card ≤ (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card) + 12 := by
    calc 2 * A.card = ∑ z ∈ (univ : Finset (Fin 4)), 2 * (col A z).card := by
          rw [← mul_sum, ← hsumk]
      _ ≤ ∑ z ∈ (univ : Finset (Fin 4)), ((col A z).card.choose 2 + 3) :=
          sum_le_sum fun z _ => two_mul_le_choose_two_add_three (col A z).card
      _ = (∑ z ∈ (univ : Finset (Fin 4)), (col A z).card.choose 2) +
            ∑ _z ∈ (univ : Finset (Fin 4)), (3 : ℕ) := by
          rw [show (fun z => (col A z).card.choose 2 + 3)
                = (fun z => (col A z).card.choose 2) + fun _ => (3 : ℕ) from by ext; simp]
          exact Finset.sum_add_distrib
      _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card) + 12 := by
          rw [← hsumd, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  -- Inequality B' (stronger): ∑ d_P ≤ r + 6, from k ≤ C(k,2) + 1 summed over the 6 pairs.
  have hLeB : (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card) ≤
      (rects A).card + 6 := by
    calc ∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card
        ≤ ∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), ((both A P).card.choose 2 + 1) :=
          sum_le_sum fun P _ => le_choose_two_add_one (both A P).card
      _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card.choose 2) +
            ∑ _P ∈ powersetCard 2 (univ : Finset (Fin 4)), (1 : ℕ) := by
          rw [show (fun P => (both A P).card.choose 2 + 1)
                = (fun P => (both A P).card.choose 2) + fun _ => (1 : ℕ) from by ext; simp]
          exact Finset.sum_add_distrib
      _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card.choose 2) +
            (powersetCard 2 (univ : Finset (Fin 4))).card * 1 := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ = (rects A).card + 6 := by
          rw [hrw, hPC]
  -- The chain is tight: ∑ d_P = 2|A| - 12.
  have heqD : (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card) = 2 * A.card - 12 := by
    omega
  -- Column part: pointwise equality forces each k_z ∈ {2, 3}.
  have hcolEq : ∀ z ∈ (univ : Finset (Fin 4)), 2 * (col A z).card = (col A z).card.choose 2 + 3 := by
    intro z hy
    rcases Nat.lt_or_ge (2 * (col A z).card) ((col A z).card.choose 2 + 3) with hlt | hge
    · exfalso
      have hsumlt : ∑ w ∈ (univ : Finset (Fin 4)), 2 * (col A w).card <
          ∑ w ∈ (univ : Finset (Fin 4)), ((col A w).card.choose 2 + 3) :=
        Finset.sum_lt_sum (f := fun w => 2 * (col A w).card)
          (g := fun w => (col A w).card.choose 2 + 3)
          (fun _ _ => two_mul_le_choose_two_add_three _) ⟨z, hy, hlt⟩
      have hg : ∑ w ∈ (univ : Finset (Fin 4)), ((col A w).card.choose 2 + 3) =
          (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card) + 12 := by
        calc ∑ w ∈ (univ : Finset (Fin 4)), ((col A w).card.choose 2 + 3)
            = (∑ z ∈ (univ : Finset (Fin 4)), (col A z).card.choose 2) +
              ∑ _z ∈ (univ : Finset (Fin 4)), (3 : ℕ) := by
              rw [show (fun w => (col A w).card.choose 2 + 3)
                    = (fun w => (col A w).card.choose 2) + fun _ => (3 : ℕ) from by ext; simp]
              exact Finset.sum_add_distrib
          _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card) + 12 := by
              rw [← hsumd, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hf : ∑ w ∈ (univ : Finset (Fin 4)), 2 * (col A w).card = 2 * A.card := by
        rw [← mul_sum, ← hsumk]
      omega
    · exact le_antisymm (two_mul_le_choose_two_add_three _) hge
  -- Each column has 2 or 3 cells.
  have hcol : ∀ z ∈ (univ : Finset (Fin 4)), (col A z).card = 2 ∨ (col A z).card = 3 := by
    intro z hy
    exact TallBox.Six.eq_two_mul_choose_add_three_imp (hcolEq z hy)
  exact hcol y (mem_univ y)

/-- 12h1 -/
theorem layerSet_of_cols (A : Finset (Fin 4 × Fin 4)) (a b c d : ℕ) (ha : a ∈ colMasks)
    (hb : b ∈ colMasks) (hc : c ∈ colMasks) (hd : d ∈ colMasks)
    (ha' : ∀ x : Fin 4, a.testBit (4 * x.val) = true ↔ x ∈ col A 0)
    (hb' : ∀ x : Fin 4, b.testBit (4 * x.val) = true ↔ x ∈ col A 1)
    (hc' : ∀ x : Fin 4, c.testBit (4 * x.val) = true ↔ x ∈ col A 2)
    (hd' : ∀ x : Fin 4, d.testBit (4 * x.val) = true ↔ x ∈ col A 3) :
    layerSet 4 4 (a + 2 * b + 4 * c + 8 * d) = A := by
  classical
  apply Finset.ext
  intro p
  obtain ⟨x, y⟩ := p
  have hmem : ((x, y) : Fin 4 × Fin 4) ∈ layerSet 4 4 (a + 2 * b + 4 * c + 8 * d) ↔
      (a + 2 * b + 4 * c + 8 * d).testBit (4 * x.val + y.val) = true := by
    simp [layerSet]
  have hcolmem : ((x, y) : Fin 4 × Fin 4) ∈ A ↔ x ∈ col A y := mem_col.symm
  rw [hmem, hcolmem]
  obtain ⟨e0, e1, e2, e3⟩ := col_bits a b c d ha hb hc hd x
  have f0 : (a + 2 * b + 4 * c + 8 * d).testBit (4 * x.val) = a.testBit (4 * x.val) := by
    simpa using e0
  have f1 : (a + 2 * b + 4 * c + 8 * d).testBit (4 * x.val + 1) = b.testBit (4 * x.val) := by
    simpa using e1
  have f2 : (a + 2 * b + 4 * c + 8 * d).testBit (4 * x.val + 2) = c.testBit (4 * x.val) := by
    simpa using e2
  have f3 : (a + 2 * b + 4 * c + 8 * d).testBit (4 * x.val + 3) = d.testBit (4 * x.val) := by
    simpa using e3
  fin_cases y <;> simp [f0, f1, f2, f3, ha', hb', hc', hd']

/-- 12h: such a layer is one of the layers that were checked. -/
theorem exists_mask (A : Finset (Fin 4 × Fin 4)) (h : 2 * A.card = (rects A).card + 18) :
    ∃ m, layerSet 4 4 m = A ∧ codeOk m = true := by
  obtain ⟨a, ha, ha'⟩ := col_ok (col A 0) (col_two_or_three A h 0)
  obtain ⟨b, hb, hb'⟩ := col_ok (col A 1) (col_two_or_three A h 1)
  obtain ⟨c, hc, hc'⟩ := col_ok (col A 2) (col_two_or_three A h 2)
  obtain ⟨d, hd, hd'⟩ := col_ok (col A 3) (col_two_or_three A h 3)
  exact ⟨a + 2 * b + 4 * c + 8 * d,
    layerSet_of_cols A a b c d ha hb hc hd ha' hb' hc' hd',
    codes_ok a b c d ha hb hc hd⟩

/-- 12i -/
theorem mem_layerCodes (m : ℕ) (hok : codeOk m = true)
    (h : 2 * (layerSet 4 4 m).card = (rects (layerSet 4 4 m)).card + 18)
    (hd : Disjoint (rects (layerSet 4 4 diagMask)) (rects (layerSet 4 4 m))) :
    (code m rectMasks, count m rectMasks) ∈ layerCodes := by
  have hcells : cells 4 4 m = (layerSet 4 4 m).card := (card_layerSet 4 4 m).symm
  have hcount : count m rectMasks = (rects (layerSet 4 4 m)).card := count_eq m
  have heq1 : 2 * cells 4 4 m = count m rectMasks + 18 := by omega
  have hb1 : Nat.beq (2 * cells 4 4 m) (count m rectMasks + 18) = true := by
    rw [Nat.beq_eq]; exact heq1
  have hz0 : code diagMask rectMasks &&& code m rectMasks = 0 :=
    code_and_eq_zero diagMask m hd
  have hb2 : Nat.beq (code diagMask rectMasks &&& code m rectMasks) 0 = true := by
    rw [Nat.beq_eq]; exact hz0
  unfold codeOk at hok
  simp only [] at hok
  rw [hb1] at hok
  rw [hb2] at hok
  have hred : (bif true then (bif true then layerCodes.contains (code m rectMasks, count m rectMasks) else true) else true)
      = layerCodes.contains (code m rectMasks, count m rectMasks) := by rfl
  rw [hred] at hok
  rw [← List.contains_iff_mem]
  exact hok

/-- 12j1: every rectangle of the list is filled in some layer. -/
theorem exists_code_bit (S : Finset (Fin 4 × Fin 4 × Fin 7)) (hS : ¬ HasBox3 S) (h : S.card = 81)
    (m : Fin 7 → ℕ) (hm : ∀ k, layerSet 4 4 (m k) = lay S k) (i : ℕ) (hi : i < 36) :
    ∃ k, (code (m k) rectMasks).testBit i = true := by
  have hlen : rectList.length = 36 := rectList_ok.1
  have hi' : i < rectList.length := by omega
  obtain ⟨r, hr⟩ : ∃ r, rectList[i]? = some r :=
    ⟨rectList.get ⟨i, hi'⟩, List.getElem?_eq_getElem hi'⟩
  have hmem := toRect_mem r (List.mem_of_getElem? hr)
  rw [Finset.mem_product] at hmem
  obtain ⟨hP, hQ⟩ := hmem
  have hcP : ((toRect r).1).card = 2 := (Finset.mem_powersetCard.mp hP).2
  have hcQ : ((toRect r).2).card = 2 := (Finset.mem_powersetCard.mp hQ).2
  obtain ⟨k, hk⟩ := rect_covered S hS h (toRect r).1 (toRect r).2 hcP hcQ
  refine ⟨k, ?_⟩
  have hm' : toRect r ∈ rects (layerSet 4 4 (m k)) := by
    rw [← hm k] at hk
    exact hk
  exact (code_bit (m k) i).mpr ⟨r, hr, hm'⟩

/-- 12j2 -/
theorem sum_count_erase (S : Finset (Fin 4 × Fin 4 × Fin 7)) (hS : ¬ HasBox3 S) (h : S.card = 81)
    (m : Fin 7 → ℕ) (hm : ∀ k, layerSet 4 4 (m k) = lay S k) (k₀ : Fin 7)
    (hk : lay S k₀ = layerSet 4 4 diagMask) :
    ∑ k ∈ univ.erase k₀, count (m k) rectMasks = 30 := by
  have hsum : ∑ k ∈ (univ : Finset (Fin 7)), count (m k) rectMasks = 36 := by
    rw [← sum_rects_447 S hS h]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [count_eq, ← hm k]
  have hk₀ : k₀ ∈ (univ : Finset (Fin 7)) := Finset.mem_univ _
  have hc0 : count (m k₀) rectMasks = 6 := by
    rw [count_eq, hm k₀, hk, ← count_eq]
    exact count_diag
  have hsplit :=
    Finset.add_sum_erase (univ : Finset (Fin 7)) (fun k => count (m k) rectMasks) hk₀
  omega

/-- Helper for 12j (i): equal rectangle sets give equal codes. -/
theorem code_of_rects_eq {m m' : ℕ}
    (h : rects (layerSet 4 4 m) = rects (layerSet 4 4 m')) :
    code m rectMasks = code m' rectMasks := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff]
  constructor
  · intro hb
    obtain ⟨r, hr, hR⟩ := (code_bit m i).mp hb
    exact (code_bit m' i).mpr ⟨r, hr, by rw [← h]; exact hR⟩
  · intro hb
    obtain ⟨r, hr, hR⟩ := (code_bit m' i).mp hb
    exact (code_bit m i).mpr ⟨r, hr, by rw [h]; exact hR⟩

/-- Helper for 12j (ii), length of the list of non-diagonal layers. -/
theorem aux_T_len (S : Finset (Fin 4 × Fin 4 × Fin 7)) (k₀ : Fin 7) (m : Fin 7 → ℕ) :
    (((univ.erase k₀).toList).map fun k =>
      (code (m k) rectMasks, count (m k) rectMasks)).length = 6 := by
  rw [List.length_map]
  simp

/-- Helper for 12j (ii), every member of the list is a layer code. -/
theorem aux_T_mem {S : Finset (Fin 4 × Fin 4 × Fin 7)} (hS : ¬ HasBox3 S) (h : S.card = 81)
    (m : Fin 7 → ℕ) (hm : ∀ k, layerSet 4 4 (m k) = lay S k) (k₀ : Fin 7)
    (hk : lay S k₀ = layerSet 4 4 diagMask) (hok : ∀ k, codeOk (m k) = true) :
    ∀ a ∈ ((univ.erase k₀).toList.map fun k =>
      (code (m k) rectMasks, count (m k) rectMasks)), a ∈ layerCodes := by
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨k, hkmem, rfl⟩ := ha
  have hne : k ≠ k₀ := by
    rw [Finset.mem_toList, Finset.mem_erase] at hkmem
    exact hkmem.1
  refine mem_layerCodes (m k) (hok k) ?_ ?_
  · rw [hm k]
    exact block_tight_447 S hS h k
  · have hd : Disjoint (rects (lay S k₀)) (rects (lay S k)) :=
      rects_disjoint S hS (Ne.symm hne)
    rw [hk, ← hm k] at hd
    exact hd

/-- Helper for 12j (ii), every count in the list is at most six. -/
theorem aux_T_le6 {S : Finset (Fin 4 × Fin 4 × Fin 7)} (hS : ¬ HasBox3 S) (h : S.card = 81)
    (m : Fin 7 → ℕ) (hm : ∀ k, layerSet 4 4 (m k) = lay S k) (k₀ : Fin 7) :
    ∀ a ∈ ((univ.erase k₀).toList.map fun k =>
      (code (m k) rectMasks, count (m k) rectMasks)), a.2 ≤ 6 := by
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨k, _, rfl⟩ := ha
  show count (m k) rectMasks ≤ 6
  have ht := block_tight_447 S hS h k
  have hc := card_le_twelve (lay S k) ht
  rw [count_eq, hm k]
  omega

/-- General fact: a nodup list mapped to pairwise-related values is pairwise. -/
theorem aux_pairwise_map {α β : Type*} [DecidableEq α] (l : List α)
    (f : α → β) (R : β → β → Prop)
    (hn : l.Nodup) (hR : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R (f a) (f b)) :
    (l.map f).Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    obtain ⟨hat, hnt⟩ := List.nodup_cons.mp hn
    show List.Pairwise R (f a :: t.map f)
    rw [List.pairwise_cons]
    refine ⟨?_, ih hnt ?_⟩
    · intro b hb
      rcases List.mem_map.mp hb with ⟨x, hxt, rfl⟩
      exact hR a (List.mem_cons.mpr (Or.inl rfl)) x (List.mem_cons.mpr (Or.inr hxt))
        (fun heq => by subst heq; exact hat hxt)
    · intro x hx y hy hxy
      exact hR x (List.mem_cons.mpr (Or.inr hx)) y (List.mem_cons.mpr (Or.inr hy)) hxy

/-- Helper for 12j (ii), the codes in the list are pairwise disjoint. -/
theorem aux_T_disj {S : Finset (Fin 4 × Fin 4 × Fin 7)} (hS : ¬ HasBox3 S) (h : S.card = 81)
    (m : Fin 7 → ℕ) (hm : ∀ k, layerSet 4 4 (m k) = lay S k) (k₀ : Fin 7) :
    (((univ.erase k₀).toList.map fun k =>
      (code (m k) rectMasks, count (m k) rectMasks))).Pairwise
      fun a b => a.1 &&& b.1 = 0 := by
  apply aux_pairwise_map _ (fun k => (code (m k) rectMasks, count (m k) rectMasks))
    (fun a b => a.1 &&& b.1 = 0)
  · exact Finset.nodup_toList _
  · intro k hkmem l hlmem hkl
    have hd : Disjoint (rects (layerSet 4 4 (m k))) (rects (layerSet 4 4 (m l))) := by
      rw [hm k, hm l]
      exact rects_disjoint S hS hkl
    exact code_and_eq_zero _ _ hd

/-- Helper for 12j (ii), the counts in the list sum to thirty. -/
theorem aux_T_sum {S : Finset (Fin 4 × Fin 4 × Fin 7)} (hS : ¬ HasBox3 S) (h : S.card = 81)
    (m : Fin 7 → ℕ) (hm : ∀ k, layerSet 4 4 (m k) = lay S k) (k₀ : Fin 7)
    (hk : lay S k₀ = layerSet 4 4 diagMask) :
    (((univ.erase k₀).toList.map fun k =>
      (code (m k) rectMasks, count (m k) rectMasks)).map Prod.snd).sum = 30 := by
  have h1 : (((univ.erase k₀).toList.map fun k =>
        (code (m k) rectMasks, count (m k) rectMasks)).map Prod.snd)
      = ((univ.erase k₀).toList.map fun k => count (m k) rectMasks) := by
    have hcomp : Prod.snd ∘ (fun k => (code (m k) rectMasks, count (m k) rectMasks))
        = fun k => count (m k) rectMasks := by
      funext k; rfl
    rw [List.map_map, hcomp]
  rw [h1, Finset.sum_map_toList]
  exact sum_count_erase S hS h m hm k₀ hk

/-- 12j: 81 cells are impossible when one layer is the layer `x ≠ y`. -/
theorem no_81_of_diag (S : Finset (Fin 4 × Fin 4 × Fin 7)) (hS : ¬ HasBox3 S) (h : S.card = 81)
    (k₀ : Fin 7) (hk : lay S k₀ = layerSet 4 4 diagMask) : False := by
  choose m hm hok using fun k => exists_mask (lay S k) (block_tight_447 S hS h k)
  have hsearch : search 6 (code diagMask rectMasks) 30 layerCodes = true := search_ok
  obtain ⟨i, hi, hcd, hall⟩ :=
    search_sound 6 (code diagMask rectMasks) 30 layerCodes
      ((univ.erase k₀).toList.map fun k => (code (m k) rectMasks, count (m k) rectMasks))
      hsearch (aux_T_len S k₀ m)
      (aux_T_mem hS h m hm k₀ hk hok)
      (aux_T_le6 hS h m hm k₀)
      (aux_T_disj hS h m hm k₀)
      (aux_T_sum hS h m hm k₀ hk)
  obtain ⟨k, hkbit⟩ := exists_code_bit S hS h m hm i hi
  by_cases hkk : k = k₀
  · have hc : code (m k) rectMasks = code diagMask rectMasks := by
      apply code_of_rects_eq
      have heq : lay S k = layerSet 4 4 diagMask := hkk ▸ hk
      rw [hm k, heq]
    rw [hc] at hkbit
    rw [hcd] at hkbit
    exact Bool.noConfusion hkbit
  · have hin : k ∈ univ.erase k₀ := Finset.mem_erase.mpr ⟨hkk, Finset.mem_univ k⟩
    have ha := hall _ (List.mem_map.mpr ⟨k, Finset.mem_toList.mpr hin, rfl⟩)
    rw [ha] at hkbit
    exact Bool.noConfusion hkbit

end TallBox.Mid
