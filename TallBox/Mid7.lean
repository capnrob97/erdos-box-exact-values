import TallBox.Mid7Fin

/-! The 4 × 5 × 5 block. Statements by Claude, proofs by Clyde. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- The block with the layers `L 0, L 1, …`. -/
def ofLay {a b c : ℕ} (L : Fin c → Finset (Fin a × Fin b)) : Finset (Fin a × Fin b × Fin c) :=
  univ.filter fun p => (p.1, p.2.1) ∈ L p.2.2

/-- 15a1 -/
theorem lay_ofLay {a b c : ℕ} (L : Fin c → Finset (Fin a × Fin b)) (k : Fin c) : lay (ofLay L) k = L k := by
  ext ⟨x, y⟩
  simp [lay, ofLay]

/-- 15a2: layers without a common rectangle obey the limit of the block. -/
theorem lim_layers {a b c M : ℕ} (hM : Lim a b c M) (L : Fin c → Finset (Fin a × Fin b))
    (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j))) : ∑ k, (L k).card ≤ M := by
  have hnb : ¬ HasBox3 (ofLay L) := by
    intro hb
    obtain ⟨k, k', hkk', R, hR1, hR2⟩ := exists_common_of_hasBox3 _ hb
    rw [lay_ofLay] at hR1 hR2
    have hd : ∀ (w : Finset (Fin a) × Finset (Fin b)), w ∈ rects (L k) → ¬(w ∈ rects (L k')) :=
      Finset.disjoint_left.mp (hL k k' (ne_of_lt hkk'))
    exact absurd hR2 (hd R hR1)
  have hle : (ofLay L).card ≤ M := hM _ hnb
  have hsum : (ofLay L).card = ∑ k, (L k).card := by
    rw [card_eq_sum_lay]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [lay_ofLay L k]
  omega

/-- The layer with rows and columns in a new order. -/
def mv {a b : ℕ} (τ : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (A : Finset (Fin a × Fin b)) : Finset (Fin a × Fin b) :=
  univ.filter fun p => (τ p.1, σ p.2) ∈ A

/-- 15b1 -/
theorem mem_mv {a b : ℕ} (τ : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (A : Finset (Fin a × Fin b)) (x : Fin a) (y : Fin b) :
    (x, y) ∈ mv τ σ A ↔ (τ x, σ y) ∈ A := by
  simp [mv]

/-- 15b2 -/
theorem mv_mv {a b : ℕ} (τ τ' : Equiv.Perm (Fin a)) (σ σ' : Equiv.Perm (Fin b)) (A : Finset (Fin a × Fin b)) :
    mv τ σ (mv τ' σ' A) = mv (τ.trans τ') (σ.trans σ') A := by
  ext ⟨x, y⟩
  simp [mem_mv]

/-- 15b3 -/
theorem mv_inv {a b : ℕ} (τ : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (A : Finset (Fin a × Fin b)) :
    mv τ.symm σ.symm (mv τ σ A) = A := by
  ext ⟨x, y⟩
  simp [mem_mv]

/-- 15b4 -/
theorem card_mv_le {a b : ℕ} (τ : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (A : Finset (Fin a × Fin b)) :
    (mv τ σ A).card ≤ A.card := by
  refine Finset.card_le_card_of_injOn (fun p => (τ p.1, σ p.2)) ?hmaps ?hinj
  · intro x hx
    exact mem_mv τ σ A x.1 x.2 |>.mp hx
  · intro x _ y _ hxy
    have hf : τ x.1 = τ y.1 := congrArg Prod.fst hxy
    have hg : σ x.2 = σ y.2 := congrArg Prod.snd hxy
    exact Prod.ext (τ.injective hf) (σ.injective hg)

/-- 15b5 -/
theorem card_mv {a b : ℕ} (τ : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (A : Finset (Fin a × Fin b)) :
    (mv τ σ A).card = A.card := by
  refine le_antisymm (card_mv_le τ σ A) ?_
  have h1 : (mv τ.symm σ.symm (mv τ σ A)).card ≤ (mv τ σ A).card := card_mv_le _ _ _
  rw [mv_inv] at h1
  exact h1

/-- 15b6: a rectangle of the moved layer comes from one of the old layer. -/
theorem rects_mv {a b : ℕ} (τ : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (A : Finset (Fin a × Fin b))
    (P : Finset (Fin a)) (Q : Finset (Fin b)) (h : (P, Q) ∈ rects (mv τ σ A)) :
    (P.map τ.toEmbedding, Q.map σ.toEmbedding) ∈ rects A := by
  simp only [rects, mem_filter, mem_product, mem_powersetCard] at h ⊢
  have hc1 : map τ.toEmbedding P ⊆ univ ∧ #(map τ.toEmbedding P) = 2 := by
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_map]
    exact h.1.1.2
  have hc2 : map σ.toEmbedding Q ⊆ univ ∧ #(map σ.toEmbedding Q) = 2 := by
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_map]
    exact h.1.2.2
  have hsub : map τ.toEmbedding P ×ˢ map σ.toEmbedding Q ⊆ A := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
    obtain ⟨x₀, hx₀, hfx⟩ := Finset.mem_map.mp hx₁
    obtain ⟨y₀, hy₀, hfy⟩ := Finset.mem_map.mp hx₂
    have hp : (τ x₀, σ y₀) = x := Prod.ext hfx hfy
    rw [← hp]
    exact mem_mv τ σ A x₀ y₀ |>.mp (h.2 (Finset.mem_product.mpr ⟨hx₀, hy₀⟩))
  exact ⟨⟨hc1, hc2⟩, hsub⟩

/-- 15b7 -/
theorem card_rects_mv_le {a b : ℕ} (τ : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (A : Finset (Fin a × Fin b)) :
    (rects (mv τ σ A)).card ≤ (rects A).card := by
  refine Finset.card_le_card_of_injOn (fun R => (R.1.map τ.toEmbedding, R.2.map σ.toEmbedding)) ?hmaps ?hinj
  · intro x hx
    exact rects_mv τ σ A x.1 x.2 hx
  · intro x _ y _ hxy
    have hf : x.1.map τ.toEmbedding = y.1.map τ.toEmbedding := congrArg Prod.fst hxy
    have hg : x.2.map σ.toEmbedding = y.2.map σ.toEmbedding := congrArg Prod.snd hxy
    exact Prod.ext (Finset.map_inj.mp hf) (Finset.map_inj.mp hg)

/-- 15b8 -/
theorem card_rects_mv {a b : ℕ} (τ : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (A : Finset (Fin a × Fin b)) :
    (rects (mv τ σ A)).card = (rects A).card := by
  refine le_antisymm (card_rects_mv_le τ σ A) ?_
  have h1 : (rects (mv τ.symm σ.symm (mv τ σ A))).card ≤ (rects (mv τ σ A)).card :=
    card_rects_mv_le _ _ _
  rw [mv_inv] at h1
  exact h1

/-- 15b9 -/
theorem disj_mv {a b : ℕ} (τ : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (A B : Finset (Fin a × Fin b))
    (h : Disjoint (rects A) (rects B)) : Disjoint (rects (mv τ σ A)) (rects (mv τ σ B)) := by
  rw [Finset.disjoint_left] at h ⊢
  intro w hw hnw
  obtain ⟨P, Q⟩ := w
  exact h (rects_mv τ σ A P Q hw) (rects_mv τ σ B P Q hnw)

/-- Row `x` as a number below 16. -/
def rowNum (A : Finset (Fin 5 × Fin 4)) (x : Fin 5) : ℕ := ∑ y ∈ both A {x}, 2 ^ y.val

/-- 15c1 -/
theorem rowNum_mv (τ : Equiv.Perm (Fin 5)) (A : Finset (Fin 5 × Fin 4)) (x : Fin 5) :
    rowNum (mv τ 1 A) x = rowNum A (τ x) := by
  have hb : both (mv τ 1 A) {x} = both A {(τ x)} := by
    ext y
    simp [mem_both, mem_mv]
  unfold rowNum
  rw [hb]

/-- 15c2 -/
theorem exists_sorted (A : Finset (Fin 5 × Fin 4)) : ∃ τ : Equiv.Perm (Fin 5), Monotone (rowNum (mv τ 1 A)) := by
  refine ⟨Tuple.sort (rowNum A), ?_⟩
  have h : rowNum (mv (Tuple.sort (rowNum A)) 1 A) = rowNum A ∘ Tuple.sort (rowNum A) := by
    funext x
    exact rowNum_mv _ _ _
  rw [h]
  exact Tuple.monotone_sort _

/-- 15c3 -/
theorem rowNum_bit (A : Finset (Fin 5 × Fin 4)) (x : Fin 5) (y : Fin 4) :
    (rowNum A x >>> y.val) % 2 = if (x, y) ∈ A then 1 else 0 := by
  rw [rowNum, (rowNum_facts _).2]
  simp [mem_both]

/-- 15c4 -/
theorem colOf_rowNum (A : Finset (Fin 5 × Fin 4)) (y : Fin 4) :
    colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) y.val = cm A y := by
  have hb : ∀ (x : Fin 5), (rowNum A x >>> y.val) % 2 = if (x, y) ∈ A then 1 else 0 :=
    fun x => rowNum_bit A x y
  have hcm : cm A y = ∑ x : Fin 5, if (x, y) ∈ A then 2 ^ x.val else 0 := by
    simp only [cm, maskOf, col]
    rw [Finset.sum_filter]
  rw [colOf, hcm, Fin.sum_univ_five]
  have key : ∀ (b c d e f : Prop) [Decidable b] [Decidable c] [Decidable d] [Decidable e]
      [Decidable f],
      ((if b then 1 else 0) + 2 * (if c then 1 else 0) + 4 * (if d then 1 else 0) +
        8 * (if e then 1 else 0) + 16 * (if f then 1 else 0)) =
      ((if b then 2 ^ (0 : ℕ) else 0) + (if c then 2 ^ (1 : ℕ) else 0) +
        (if d then 2 ^ (2 : ℕ) else 0) + (if e then 2 ^ (3 : ℕ) else 0) +
        (if f then 2 ^ (4 : ℕ) else 0)) := by
    intros b c d e f
    split_ifs <;> rfl
  simp only [hb, key]
  rfl

/-- 15c5 -/
theorem layOf_cm (A : Finset (Fin 5 × Fin 4)) : layOf (cm A 0) (cm A 1) (cm A 2) (cm A 3) = A := by
  ext ⟨x, y⟩
  simp only [layOf, mem_filter, mem_univ, true_and]
  have hcol : (![cm A 0, cm A 1, cm A 2, cm A 3] y).testBit x.val = decide ((x, y) ∈ A) := by
    fin_cases y <;> exact mask_bit (col A _) x |>.trans (by simp [mem_col])
  rw [hcol]
  constructor
  · intro h
    exact of_decide_eq_true h
  · intro h
    exact decide_eq_true h

/-- 15d1 -/
theorem sorted_first (A : Finset (Fin 5 × Fin 4)) (hA : Monotone (rowNum A)) (h15 : A.card = 15)
    (h14 : (rects A).card ≤ 14) : (cm A 0, cm A 1, cm A 2, cm A 3) ∈ firsts := by
  have hr : ∀ x : Fin 5, rowNum A x ∈ r16 := fun x => (rowNum_facts _).1
  have m01 : rowNum A 0 ≤ rowNum A 1 := hA (by decide)
  have m12 : rowNum A 1 ≤ rowNum A 2 := hA (by decide)
  have m23 : rowNum A 2 ≤ rowNum A 3 := hA (by decide)
  have m34 : rowNum A 3 ≤ rowNum A 4 := hA (by decide)
  have hs : lsize (cm A 0) (cm A 1) (cm A 2) (cm A 3) = 15 := by
    have h : (info A).2.2 = A.card := info_size A
    simp only [info] at h
    rw [h, h15]
  have hc : lcount (cm A 0) (cm A 1) (cm A 2) (cm A 3) ≤ 14 := by
    have h : (info A).2.1 = (rects A).card := info_count A
    simp only [info] at h
    rw [h]
    exact h14
  have e0 : colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 0 = cm A 0 :=
    colOf_rowNum A ⟨0, by decide⟩
  have e1 : colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 1 = cm A 1 :=
    colOf_rowNum A ⟨1, by decide⟩
  have e2 : colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 2 = cm A 2 :=
    colOf_rowNum A ⟨2, by decide⟩
  have e3 : colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 3 = cm A 3 :=
    colOf_rowNum A ⟨3, by decide⟩
  -- descent through firsts_ok: instantiate each binder, then drop the order condition
  have h1 := List.all_eq_true.mp firsts_ok _ (hr 0)
  have h2 := List.all_eq_true.mp h1 _ (hr 1)
  rw [Nat.ble_eq.mpr m01, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 _ (hr 2)
  rw [Nat.ble_eq.mpr m12, Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 _ (hr 3)
  rw [Nat.ble_eq.mpr m23, Bool.not_true, Bool.false_or] at h4
  have h5 := List.all_eq_true.mp h4 _ (hr 4)
  rw [Nat.ble_eq.mpr m34, Bool.not_true, Bool.false_or] at h5
  -- now h5 : !((beq ... 15 && ble ... 14)) || firsts.contains (...) = true
  have h6 : (lsize (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 0)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 1)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 2)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 3)).beq 15 = true := by
    rw [e0, e1, e2, e3]; exact Nat.beq_eq.mpr hs
  have h7 : (lcount (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 0)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 1)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 2)
      (colOf (rowNum A 0) (rowNum A 1) (rowNum A 2) (rowNum A 3) (rowNum A 4) 3)).ble 14 = true := by
    rw [e0, e1, e2, e3]; exact Nat.ble_eq.mpr hc
  simp only [h6, h7] at h5
  simp only [Bool.true_and, Bool.not_true, Bool.false_or] at h5
  rw [e0, e1, e2, e3] at h5
  exact List.contains_iff_mem.mp h5

/-- 15d2: every candidate for the first layer can be moved to a starting layer. -/
theorem exists_start (A : Finset (Fin 5 × Fin 4)) (h15 : A.card = 15) (h14 : (rects A).card ≤ 14) :
    ∃ τ σ, check1 (cm (mv τ σ A) 0) (cm (mv τ σ A) 1) (cm (mv τ σ A) 2) (cm (mv τ σ A) 3) = true := by
  obtain ⟨τ0, hmono⟩ := exists_sorted A
  have hc15 : (mv τ0 1 A).card = 15 := (card_mv τ0 1 A).trans h15
  have hc14 : (rects (mv τ0 1 A)).card ≤ 14 := by
    rw [card_rects_mv]
    exact h14
  have hf : (cm (mv τ0 1 A) 0, cm (mv τ0 1 A) 1, cm (mv τ0 1 A) 2, cm (mv τ0 1 A) 3) ∈ firsts :=
    sorted_first _ hmono hc15 hc14
  obtain ⟨s, hs, σ, τ, h⟩ := firsts_perm _ hf
  have layOf_f : layOf (cm (mv τ0 1 A) 0) (cm (mv τ0 1 A) 1) (cm (mv τ0 1 A) 2) (cm (mv τ0 1 A) 3) = mv τ0 1 A :=
    layOf_cm _
  have key : mv τ σ (mv τ0 1 A) = layOf s.1 s.2.1 s.2.2.1 s.2.2.2 := by
    ext ⟨x, y⟩
    rw [mem_mv]
    rw [← h x y, layOf_f]
  have hs' := start_cols s hs
  obtain ⟨a, b, c, d⟩ := s
  simp only at hs'
  generalize layOf a b c d = X at key hs' ⊢
  use τ.trans τ0, σ.trans 1
  rw [← mv_mv, key]
  simp only [Prod.mk.injEq] at hs'
  obtain ⟨h0, h1, h2, h3⟩ := hs'
  rw [h0, h1, h2, h3]
  exact start_check (a, b, c, d) hs

/-- 15e1: sort by size, then by number of rectangles. -/
theorem five_numbers (n r : Fin 5 → ℕ) (hr : ∀ i, r i < 200) (h2 : ∀ i j, i ≠ j → n i + n j ≤ 30)
    (h4 : ∀ i, 13 ≤ n i) (h : ∑ i, n i = 73) :
    ∃ π : Equiv.Perm (Fin 5), n (π 0) = 15 ∧ n (π 1) = 15 ∧ n (π 2) = 15 ∧ 14 ≤ n (π 3) ∧ 13 ≤ n (π 4) ∧
      n (π 3) + n (π 4) = 28 ∧ r (π 0) ≤ r (π 1) ∧ r (π 1) ≤ r (π 2) := by
  classical
  let κ : Fin 5 → ℕ := fun i => 200 * (30 - n i) + r i
  have hle : ∀ i, n i ≤ 30 := by
    intro i
    obtain ⟨j, hij⟩ : ∃ j : Fin 5, i ≠ j := by
      refine ⟨⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
      intro hEq
      have hv : ((i.val + 1) % 5 : ℕ) = i.val := (congrArg Fin.val hEq).symm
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
  have b0 := hle (π 0)
  have b1 := hle (π 1)
  have b2 := hle (π 2)
  have b3 := hle (π 3)
  have b4 := hle (π 4)
  have g0 := hr (π 0)
  have g1 := hr (π 1)
  have g2 := hr (π 2)
  have g3 := hr (π 3)
  have g4 := hr (π 4)
  have f0 := h4 (π 0)
  have f1 := h4 (π 1)
  have f2 := h4 (π 2)
  have f3 := h4 (π 3)
  have f4 := h4 (π 4)
  -- distinctness of the five indices π 0, …, π 4: π is injective.
  have d01 : π 0 ≠ π 1 := fun hh => absurd (π.injective hh) (by decide)
  have d02 : π 0 ≠ π 2 := fun hh => absurd (π.injective hh) (by decide)
  have d12 : π 1 ≠ π 2 := fun hh => absurd (π.injective hh) (by decide)
  have p01 : n (π 0) + n (π 1) ≤ 30 := h2 _ _ d01
  have p02 : n (π 0) + n (π 2) ≤ 30 := h2 _ _ d02
  have p12 : n (π 1) + n (π 2) ≤ 30 := h2 _ _ d12
  -- the sum over the permuted indices equals the original sum
  have sum73 : ∑ i : Fin 5, n (π i) = 73 := by
    rw [show (∑ i : Fin 5, n (π i)) = ∑ i : Fin 5, n i from π.sum_comp _ _ (fun x _ => Finset.mem_univ _)]
    exact h
  rw [Fin.sum_univ_five] at sum73
  simp only [κ] at o0 o1 o2 o3 b0 b1 b2 b3 b4 g0 g1 g2 g3 g4 f0 f1 f2 f3 f4 p01 p02 p12 sum73
  refine ⟨π, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- 15e2 -/
theorem two_layers (A B : Finset (Fin 5 × Fin 4)) (h : Disjoint (rects A) (rects B)) : A.card + B.card ≤ 30 := by
  have this := lim_layers lim_5_4_2 ![A, B] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h | exact h.symm)
  rw [Fin.sum_univ_two] at this
  simpa using this

/-- 15e3 -/
theorem each_ge (L : Fin 5 → Finset (Fin 5 × Fin 4)) (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j)))
    (h : ∑ k, (L k).card = 73) (i : Fin 5) : 13 ≤ (L i).card := by
  have this := lim_layers lim_5_4_4 (fun k => L (i.succAbove k)) (by
    intro a b hab
    exact hL _ _ (fun hh => hab (Fin.succAbove_right_injective hh)))
  rw [Fin.sum_univ_succAbove _ i] at h
  omega

/-- 15e4 -/
theorem sum_rects_layers (L : Fin 5 → Finset (Fin 5 × Fin 4)) (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j))) :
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

/-- 15f0: no five layers with these sizes, already in the right order. -/
theorem no_five_sorted (M : Fin 5 → Finset (Fin 5 × Fin 4)) (hM : ∀ i j, i ≠ j → Disjoint (rects (M i)) (rects (M j)))
    (n0 : (M 0).card = 15) (n1 : (M 1).card = 15) (n2 : (M 2).card = 15) (n3 : 14 ≤ (M 3).card) (n4 : 13 ≤ (M 4).card)
    (n34 : (M 3).card + (M 4).card = 28) (r01 : (rects (M 0)).card ≤ (rects (M 1)).card)
    (r12 : (rects (M 1)).card ≤ (rects (M 2)).card) : False := by
  have hsum := sum_rects_layers M hM
  rw [Fin.sum_univ_five] at hsum
  have h3m := three_mul_card_54 (M 3)
  have h4m := three_mul_card_54 (M 4)
  obtain ⟨τ, σ, hc⟩ := exists_start (M 0) n0 (by omega)
  have d : ∀ i j, i ≠ j → Disjoint (rects (mv τ σ (M i))) (rects (mv τ σ (M j))) := by
    intro i j hij
    exact disj_mv τ σ (M i) (M j) (hM i j hij)
  have sing : ∀ (x : Finset (Fin 5 × Fin 4)), [x].Pairwise fun X Y => Disjoint (rects X) (rects Y) :=
    fun x => .cons (fun b hb => absurd hb (by simp)) List.Pairwise.nil
  have hpair2 : [mv τ σ (M 3), mv τ σ (M 4)].Pairwise fun X Y => Disjoint (rects X) (rects Y) := by
    refine List.pairwise_cons.mpr ⟨?_, sing _⟩
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hfalse
    · exact d 3 4 (by decide)
  have hpair3 : [mv τ σ (M 2), mv τ σ (M 3), mv τ σ (M 4)].Pairwise fun X Y => Disjoint (rects X) (rects Y) := by
    refine List.pairwise_cons.mpr ⟨?_, hpair2⟩
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | hfalse
    · exact d 2 3 (by decide)
    · exact d 2 4 (by decide)
  have hpair4 : [mv τ σ (M 1), mv τ σ (M 2), mv τ σ (M 3), mv τ σ (M 4)].Pairwise fun X Y => Disjoint (rects X) (rects Y) := by
    refine List.pairwise_cons.mpr ⟨?_, hpair3⟩
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | hfalse
    · exact d 1 2 (by decide)
    · exact d 1 3 (by decide)
    · exact d 1 4 (by decide)
  have hpair : [mv τ σ (M 0), mv τ σ (M 1), mv τ σ (M 2), mv τ σ (M 3), mv τ σ (M 4)].Pairwise fun X Y => Disjoint (rects X) (rects Y) := by
    refine List.pairwise_cons.mpr ⟨?_, hpair4⟩
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | hfalse
    · exact d 0 1 (by decide)
    · exact d 0 2 (by decide)
    · exact d 0 3 (by decide)
    · exact d 0 4 (by decide)
  refine no_five_of_start (mv τ σ (M 0)) (mv τ σ (M 1)) (mv τ σ (M 2)) (mv τ σ (M 3)) (mv τ σ (M 4)) hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hpair
  · rw [card_mv]; exact n1
  · rw [card_mv]; exact n2
  · rw [card_mv]; omega
  · rw [card_mv]; omega
  · have hs : (mv τ σ (M 3)).card + (mv τ σ (M 4)).card = 28 := by
      rw [card_mv, card_mv]
      exact n34
    exact hs
  · rw [card_rects_mv, card_rects_mv]; exact r01
  · rw [card_rects_mv, card_rects_mv]; exact r12
  · rw [card_rects_mv, card_rects_mv, card_rects_mv]
    omega

/-- 15f1 -/
theorem no_73 (L : Fin 5 → Finset (Fin 5 × Fin 4)) (hL : ∀ i j, i ≠ j → Disjoint (rects (L i)) (rects (L j)))
    (h : ∑ k, (L k).card = 73) : False := by
  have hr : ∀ i, (rects (L i)).card < 200 := fun i =>
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (sum_rects_layers L hL)).trans_lt (by decide)
  have h2 : ∀ i j, i ≠ j → (L i).card + (L j).card ≤ 30 := fun i j hij =>
    two_layers (L i) (L j) (hL i j hij)
  have h4 : ∀ i, 13 ≤ (L i).card := each_ge L hL h
  obtain ⟨π, a0, a1, a2, b3, c4, d34, e01, e12⟩ :=
    five_numbers (fun k => (L k).card) (fun k => (rects (L k)).card) hr h2 h4 h
  exact no_five_sorted (fun k => L (π k)) (by
      intro i j hij
      exact hL _ _ (fun hh => hij (π.injective hh))) a0 a1 a2 b3 c4 d34 e01 e12

/-- 15f2 -/
theorem lim_5_4_5 : Lim 5 4 5 72 := by
  intro S hS
  by_contra hcontra
  simp only [not_le] at hcontra
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (by omega : 73 ≤ S.card)
  have hT : ¬ HasBox3 T := fun hbox => hS (HasBox3_of_subset hTsub hbox)
  exact no_73 (lay T) (fun i j hij => rects_disjoint T hT hij) ((card_eq_sum_lay T).symm.trans hTcard)

/-- 15f3 -/
theorem lim_4_5_5 : Lim 4 5 5 72 := lim_swap lim_5_4_5

/-- 15f4: and 72 is possible. -/
theorem sizes3_4_5_5 : IsGreatest (Sizes3 4 5 5) 72 := by
  obtain ⟨h1, h2, h3⟩ := check455
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_4_5_5 S hS

end TallBox.Mid
