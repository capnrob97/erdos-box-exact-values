import TallBox.Mid

/-! The 3 × 5 × 6 block. Statements by Claude, proofs by Clyde. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- Helper for 10d: a set with at least two elements has a subset of size exactly two. -/
theorem exists_subset_card_two {α : Type*} [DecidableEq α] {s : Finset α}
    (h : 2 ≤ s.card) : ∃ Q ⊆ s, Q.card = 2 := by
  have h1 : 1 < s.card := by omega
  rw [Finset.one_lt_card_iff] at h1
  obtain ⟨x, y, hx, hy, hxy⟩ := h1
  refine ⟨{x, y}, ?_, Finset.card_pair hxy⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

/-- 10a: when the counting bound (`t = 2`, `u = 2`) is reached in a 3 × 5 layer, every column has
2 or 3 cells and every two rows share 2 or 3 columns. -/
theorem tight_35 (A : Finset (Fin 3 × Fin 5)) (h : 4 * A.card = (rects A).card + 39) :
    (∀ y, (col A y).card = 2 ∨ (col A y).card = 3) ∧
    (∀ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card = 2 ∨ (both A P).card = 3) := by
  classical
  -- Sum identities.
  have hsumk : ∑ y ∈ (univ : Finset (Fin 5)), (col A y).card = A.card := by
    rw [← card_eq_sum_col]
  have hsumd : ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card =
      ∑ y ∈ (univ : Finset (Fin 5)), (col A y).card.choose 2 := sum_both_card_eq_sum_choose_col A
  have hrw : (rects A).card = ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card.choose 2 :=
    card_rects_eq_sum_choose_both A
  -- Cardinality of the pair family.
  have hPC : (powersetCard 2 (univ : Finset (Fin 3))).card = 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  -- Inequality A: 2|A| ≤ ∑ d_P + 15.
  have hLeA : 2 * A.card ≤ (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card) + 15 := by
    calc 2 * A.card = ∑ y ∈ (univ : Finset (Fin 5)), 2 * (col A y).card := by
          rw [← mul_sum, ← hsumk]
      _ ≤ ∑ y ∈ (univ : Finset (Fin 5)), ((col A y).card.choose 2 + 3) :=
          sum_le_sum fun y _ => two_mul_le_choose_two_add_three (col A y).card
      _ = (∑ y ∈ (univ : Finset (Fin 5)), (col A y).card.choose 2) + ∑ _y ∈ (univ : Finset (Fin 5)), (3 : ℕ) := by
          rw [show (fun y => (col A y).card.choose 2 + 3)
                = (fun y => (col A y).card.choose 2) + fun _ => (3 : ℕ) from by ext; simp]
          exact Finset.sum_add_distrib
      _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card) + 15 := by
          rw [← hsumd, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  -- Inequality B: 2 ∑ d_P ≤ r + 9.
  have hLeB : 2 * (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card) ≤
      (rects A).card + 9 := by
    calc 2 * (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card)
        = ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), 2 * (both A P).card := by rw [← mul_sum]
      _ ≤ ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), ((both A P).card.choose 2 + 3) :=
          sum_le_sum fun P _ => two_mul_le_choose_two_add_three (both A P).card
      _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card.choose 2) +
            ∑ _P ∈ powersetCard 2 (univ : Finset (Fin 3)), (3 : ℕ) := by
          rw [show (fun P => (both A P).card.choose 2 + 3)
                = (fun P => (both A P).card.choose 2) + fun _ => (3 : ℕ) from by ext; simp]
          exact Finset.sum_add_distrib
      _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card.choose 2) +
            (powersetCard 2 (univ : Finset (Fin 3))).card * 3 := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ = (rects A).card + 9 := by
          rw [hrw, hPC]
  -- The chain 4|A| ≤ 2∑d + 30 ≤ r + 39 = 4|A| is tight.
  have heqD : (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card) = 2 * A.card - 15 := by
    omega
  -- Column part: pointwise equality forces each k_y ∈ {2, 3}.
  have hcolEq : ∀ y ∈ (univ : Finset (Fin 5)), 2 * (col A y).card = (col A y).card.choose 2 + 3 := by
    intro y hy
    rcases Nat.lt_or_ge (2 * (col A y).card) ((col A y).card.choose 2 + 3) with hlt | hge
    · exfalso
      have hsumlt : ∑ z ∈ (univ : Finset (Fin 5)), 2 * (col A z).card <
          ∑ z ∈ (univ : Finset (Fin 5)), ((col A z).card.choose 2 + 3) :=
        Finset.sum_lt_sum (f := fun z => 2 * (col A z).card)
          (g := fun z => (col A z).card.choose 2 + 3)
          (fun _ _ => two_mul_le_choose_two_add_three _) ⟨y, hy, hlt⟩
      have hg : ∑ z ∈ (univ : Finset (Fin 5)), ((col A z).card.choose 2 + 3) =
          (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card) + 15 := by
        calc ∑ z ∈ (univ : Finset (Fin 5)), ((col A z).card.choose 2 + 3)
            = (∑ y ∈ (univ : Finset (Fin 5)), (col A y).card.choose 2) +
              ∑ _y ∈ (univ : Finset (Fin 5)), (3 : ℕ) := by
              rw [show (fun z => (col A z).card.choose 2 + 3)
                    = (fun z => (col A z).card.choose 2) + fun _ => (3 : ℕ) from by ext; simp]
              exact Finset.sum_add_distrib
          _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card) + 15 := by
              rw [← hsumd, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hf : ∑ z ∈ (univ : Finset (Fin 5)), 2 * (col A z).card = 2 * A.card := by
        rw [← mul_sum, ← hsumk]
      omega
    · exact le_antisymm (two_mul_le_choose_two_add_three _) hge
  constructor
  · intro y
    rcases TallBox.Six.eq_two_mul_choose_add_three_imp (hcolEq y (mem_univ y)) with c | c
    · exact Or.inl c
    · exact Or.inr c
  · -- Pair part: pointwise equality forces each d_P ∈ {2, 3}.
    intro P₀ hP₀
    have hpairEq : 2 * (both A P₀).card = (both A P₀).card.choose 2 + 3 := by
      rcases Nat.lt_or_ge (2 * (both A P₀).card) ((both A P₀).card.choose 2 + 3) with hlt | hge
      · exfalso
        have hsumlt : ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 3)), 2 * (both A Q).card <
            ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 3)), ((both A Q).card.choose 2 + 3) :=
          Finset.sum_lt_sum (f := fun Q => 2 * (both A Q).card)
            (g := fun Q => (both A Q).card.choose 2 + 3)
            (fun _ _ => two_mul_le_choose_two_add_three _) ⟨P₀, hP₀, hlt⟩
        have hg : ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 3)), ((both A Q).card.choose 2 + 3) =
            (rects A).card + 9 := by
          calc ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 3)), ((both A Q).card.choose 2 + 3)
              = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card.choose 2) +
                  ∑ _P ∈ powersetCard 2 (univ : Finset (Fin 3)), (3 : ℕ) := by
                rw [show (fun Q => (both A Q).card.choose 2 + 3)
                      = (fun Q => (both A Q).card.choose 2) + fun _ => (3 : ℕ) from by ext; simp]
                exact Finset.sum_add_distrib
            _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A P).card.choose 2) +
                  (powersetCard 2 (univ : Finset (Fin 3))).card * 3 := by
                rw [Finset.sum_const, Nat.nsmul_eq_mul]
            _ = (rects A).card + 9 := by
                rw [hrw, hPC]
        have hf : ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 3)), 2 * (both A Q).card =
            2 * (∑ Q ∈ powersetCard 2 (univ : Finset (Fin 3)), (both A Q).card) := by
          rw [← mul_sum]
        omega
      · exact le_antisymm (two_mul_le_choose_two_add_three _) hge
    rcases TallBox.Six.eq_two_mul_choose_add_three_imp hpairEq with c | c
    · exact Or.inl c
    · exact Or.inr c

/-- 10b -/
theorem eleven_le (A : Finset (Fin 3 × Fin 5)) (h : 4 * A.card = (rects A).card + 39) :
    11 ≤ A.card := by
  classical
  obtain ⟨hcol, hpair⟩ := tight_35 A h
  have hr : (rects A).card = ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), ((both A P).card.choose 2) :=
    card_rects_eq_sum_choose_both A
  have hPC : (powersetCard 2 (univ : Finset (Fin 3))).card = 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  -- Each d_P ∈ {2, 3}, so C(d_P, 2) ≥ 1; there are 3 pairs, hence r ≥ 3.
  have hr_ge : 3 ≤ (rects A).card := by
    calc 3 = ∑ _P ∈ powersetCard 2 (univ : Finset (Fin 3)), (1 : ℕ) := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, hPC]
      _ ≤ ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), ((both A P).card.choose 2) := by
          apply Finset.sum_le_sum
          intro P hP
          rcases hpair P hP with c | c
          · rw [c]; decide
          · rw [c]; decide
      _ = (rects A).card := hr.symm
  omega

/-- 10c: with 66 cells, every layer reaches the bound and has 11 cells. -/
theorem block_tight (S : Finset (Fin 3 × Fin 5 × Fin 6)) (hS : ¬ HasBox3 S) (h : S.card = 66) :
    ∀ k, (lay S k).card = 11 ∧ 4 * (lay S k).card = (rects (lay S k)).card + 39 := by
  classical
  -- Per-layer bound from the general count with t = u = 2.
  have hcl : ∀ k, 4 * (lay S k).card ≤ (rects (lay S k)).card + 39 := by
    intro k
    have hc := count_layer (lay S k) 2 2
    norm_num at hc
    omega
  -- Sum over the six layers.
  have hsum : ∑ k, (4 * (lay S k).card) ≤ ∑ k, ((rects (lay S k)).card + 39) :=
    Finset.sum_le_sum fun k _ => hcl k
  have hsum' : 264 ≤ ∑ k, (rects (lay S k)).card + 6 * 39 := by
    calc 264 = 4 * 66 := by norm_num
      _ = 4 * S.card := by rw [h]
      _ = ∑ k, (4 * (lay S k).card) := by rw [← mul_sum, ← card_eq_sum_lay]
      _ ≤ ∑ k, ((rects (lay S k)).card + 39) := hsum
      _ = (∑ k, (rects (lay S k)).card) + ∑ _k ∈ (univ : Finset (Fin 6)), (39 : ℕ) := by
          rw [show (fun k => (rects (lay S k)).card + 39)
                = (fun k => (rects (lay S k)).card) + fun _ => (39 : ℕ) from by ext; simp]
          exact Finset.sum_add_distrib
      _ = (∑ k, (rects (lay S k)).card) + 6 * 39 := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  -- The global count bound on the total number of rectangles.
  have hrs : ∑ k, (rects (lay S k)).card ≤ 30 := by
    have hle := sum_rects_le S hS
    rwa [show Nat.choose 3 2 * Nat.choose 5 2 = 30 from by decide] at hle
  -- Split the right-hand sum once and evaluate the constant part.
  have hsplit : ∀ j ∈ (univ : Finset (Fin 6)),
      ∑ k, ((rects (lay S k)).card + 39)
        = (∑ k, (rects (lay S k)).card) + 234 := by
    intro _ _
    calc ∑ k, ((rects (lay S k)).card + 39)
        = (∑ k, (rects (lay S k)).card) + ∑ _k ∈ (univ : Finset (Fin 6)), (39 : ℕ) := by
          rw [show (fun k => (rects (lay S k)).card + 39)
                = (fun k => (rects (lay S k)).card) + fun _ => (39 : ℕ) from by ext; simp]
          exact Finset.sum_add_distrib
      _ = (∑ k, (rects (lay S k)).card) + 234 := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] <;> omega
  have hsumL : ∑ k, (4 * (lay S k).card) = 264 := by
    calc ∑ k, (4 * (lay S k).card) = 4 * S.card := by rw [← mul_sum, ← card_eq_sum_lay]
      _ = 264 := by omega
  -- Per-layer tightness: a strict layer bound would break the total count.
  have htight : ∀ k, 4 * (lay S k).card = (rects (lay S k)).card + 39 := by
    intro k₀
    rcases Nat.lt_or_ge (4 * (lay S k₀).card) ((rects (lay S k₀)).card + 39) with hlt | hge
    · exfalso
      have hsumlt : ∑ k, (4 * (lay S k).card) < ∑ k, ((rects (lay S k)).card + 39) :=
        Finset.sum_lt_sum (f := fun i => 4 * (lay S i).card)
          (g := fun i => (rects (lay S i)).card + 39)
          (fun i _ => hcl i) ⟨k₀, mem_univ k₀, hlt⟩
      rw [hsumL, hsplit k₀ (mem_univ k₀)] at hsumlt
      omega
    · exact le_antisymm (hcl k₀) hge
  -- Each layer has ≥ 11 cells and the total is exactly 66: every layer has exactly 11.
  have hcard : ∀ k, (lay S k).card = 11 := by
    intro k₀
    have h₁₁ : 11 ≤ (lay S k₀).card := eleven_le (lay S k₀) (htight k₀)
    rcases Nat.lt_or_ge ((lay S k₀).card) 12 with hlt | hge
    · omega
    · exfalso
      -- If one layer had ≥ 12 cells, the total would exceed 66.
      have hsum : ∑ k, (lay S k).card = 66 := by rw [← card_eq_sum_lay, h]
      have hle : ∀ k ∈ (univ : Finset (Fin 6)), 11 ≤ (lay S k).card :=
        fun k _ => eleven_le (lay S k) (htight k)
      have hsplit' : ∑ k, (lay S k).card
          = (lay S k₀).card + ∑ k ∈ (univ : Finset (Fin 6)).erase k₀, (lay S k).card := by
        have heq : ∑ k ∈ insert k₀ ((univ : Finset (Fin 6)).erase k₀), (lay S k).card
            = (lay S k₀).card + ∑ k ∈ (univ : Finset (Fin 6)).erase k₀, (lay S k).card :=
          Finset.sum_insert (Finset.notMem_erase k₀ _)
        rwa [Finset.insert_erase (mem_univ k₀)] at heq
      have hE : ∑ k ∈ (univ : Finset (Fin 6)).erase k₀, (lay S k).card ≥ 55 := by
        calc ∑ k ∈ (univ : Finset (Fin 6)).erase k₀, (lay S k).card
            ≥ ∑ _k ∈ (univ : Finset (Fin 6)).erase k₀, (11 : ℕ) :=
              Finset.sum_le_sum fun i hi => hle i (Finset.mem_of_mem_erase hi)
          _ = ((univ : Finset (Fin 6)).erase k₀).card * 11 := by
              rw [Finset.sum_const, Nat.nsmul_eq_mul]
          _ ≥ 5 * 11 := by
              apply Nat.mul_le_mul_right 11
              rw [Finset.card_erase_of_mem (mem_univ k₀), Finset.card_univ, Fintype.card_fin]
      omega
  exact fun k => ⟨hcard k, htight k⟩

/-- 10d: for two rows, the common columns in two different layers have at most one in common. -/
theorem both_inter {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S)
    (P : Finset (Fin a)) (hP : P ∈ powersetCard 2 (univ : Finset (Fin a))) {k k' : Fin c}
    (hk : k ≠ k') : (both (lay S k) P ∩ both (lay S k') P).card ≤ 1 := by
  classical
  by_contra hcon
  have h2 : 2 ≤ (both (lay S k) P ∩ both (lay S k') P).card := by omega
  obtain ⟨Q, hQs, hQ⟩ := exists_subset_card_two h2
  have hPc : P.card = 2 := Finset.mem_powersetCard.mp hP |>.2
  have hQu : Q ∈ powersetCard 2 (univ : Finset (Fin b)) := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hQ⟩
  have hpU : P ∈ powersetCard 2 (univ : Finset (Fin a)) := hP
  have hsubk : P ×ˢ Q ⊆ lay S k := by
    intro p hp
    obtain ⟨x, y⟩ := p
    have hp' : x ∈ P ∧ y ∈ Q := Finset.mem_product.mp hp
    exact mem_both.mp (Finset.mem_inter.mp (hQs hp'.2)).1 x hp'.1
  have hsubk' : P ×ˢ Q ⊆ lay S k' := by
    intro p hp
    obtain ⟨x, y⟩ := p
    have hp' : x ∈ P ∧ y ∈ Q := Finset.mem_product.mp hp
    exact mem_both.mp (Finset.mem_inter.mp (hQs hp'.2)).2 x hp'.1
  have memprod : ((P, Q) : Finset (Fin a) × Finset (Fin b)) ∈
      powersetCard 2 (univ : Finset (Fin a)) ×ˢ powersetCard 2 (univ : Finset (Fin b)) := by
    rw [Finset.mem_product]
    exact ⟨hpU, hQu⟩
  have hrk : (P, Q) ∈ rects (lay S k) := by
    rw [rects, Finset.mem_filter]
    exact ⟨memprod, hsubk⟩
  have hrk' : (P, Q) ∈ rects (lay S k') := by
    rw [rects, Finset.mem_filter]
    exact ⟨memprod, hsubk'⟩
  have hdisj := rects_disjoint S hS hk
  rw [Finset.disjoint_left] at hdisj
  exact hdisj hrk hrk'

/-- 10e: for two rows, every pair of columns is common in at most one layer. -/
theorem sum_choose_both_le {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S)
    (P : Finset (Fin a)) (hP : P ∈ powersetCard 2 (univ : Finset (Fin a))) :
    ∑ k, (both (lay S k) P).card.choose 2 ≤ b.choose 2 := by
  classical
  -- Pairwise disjointness of the families `powersetCard 2 (both(lay S k) P)`.
  have hpd : ((univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint
      (fun k => powersetCard 2 (both (lay S k) P)) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro Q hQi hQj
    obtain ⟨hQiS, hQic⟩ := Finset.mem_powersetCard.mp hQi
    obtain ⟨hQjS, hQjc⟩ := Finset.mem_powersetCard.mp hQj
    have hsub : Q ⊆ both (lay S i) P ∩ both (lay S j) P := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hQiS hx, hQjS hx⟩
    have hle : (both (lay S i) P ∩ both (lay S j) P).card ≤ 1 := both_inter S hS P hP hij
    have h2 : 2 ≤ (both (lay S i) P ∩ both (lay S j) P).card := by
      rw [← hQic]
      exact Finset.card_le_card hsub
    omega
  calc ∑ k, (both (lay S k) P).card.choose 2
      = ∑ k, (powersetCard 2 (both (lay S k) P)).card := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.card_powersetCard]
    _ = ((univ : Finset (Fin c)).biUnion fun k => powersetCard 2 (both (lay S k) P)).card :=
        (Finset.card_biUnion hpd).symm
    _ ≤ (powersetCard 2 (univ : Finset (Fin b))).card := by
        refine Finset.card_le_card ?_
        intro Q hQ
        rw [Finset.mem_biUnion] at hQ
        obtain ⟨k, _, hk⟩ := hQ
        rw [Finset.mem_powersetCard] at hk ⊢
        exact ⟨Finset.Subset.trans hk.1 (Finset.subset_univ _), hk.2⟩
    _ = b.choose 2 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- 10f: for two rows and one column. -/
theorem sum_both_sub_one_le {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S)
    (P : Finset (Fin a)) (hP : P ∈ powersetCard 2 (univ : Finset (Fin a))) (y : Fin b) :
    ∑ k ∈ univ.filter (fun k => y ∈ both (lay S k) P), ((both (lay S k) P).card - 1) ≤ b - 1 := by
  classical
  set F := univ.filter (fun k => y ∈ both (lay S k) P)
  -- On `F`, subtracting one is erasing the column `y`.
  have hterm : ∑ k ∈ F, ((both (lay S k) P).card - 1)
      = ∑ k ∈ F, ((both (lay S k) P).erase y).card := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_filter] at hk
    exact (Finset.card_erase_of_mem hk.2).symm
  -- The erased sets are pairwise disjoint, by 10d.
  have hpd : (F : Set (Fin c)).PairwiseDisjoint
      (fun k => (both (lay S k) P).erase y) := by
    intro i hi j hj hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro z hzi hjz
    rw [Finset.mem_erase] at hzi hjz
    have hyi : y ∈ both (lay S i) P := (Finset.mem_filter.mp hi).2
    have hyj : y ∈ both (lay S j) P := (Finset.mem_filter.mp hj).2
    have hzi' : z ∈ both (lay S i) P ∩ both (lay S j) P :=
      Finset.mem_inter.mpr ⟨hzi.2, hjz.2⟩
    have hyi' : y ∈ both (lay S i) P ∩ both (lay S j) P :=
      Finset.mem_inter.mpr ⟨hyi, hyj⟩
    have hle := both_inter S hS P hP hij
    have h2 : 2 ≤ (both (lay S i) P ∩ both (lay S j) P).card := by
      have hsub : ({z, y} : Finset (Fin b)) ⊆ both (lay S i) P ∩ both (lay S j) P := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hzi'
        · exact hyi'
      calc 2 = ({z, y} : Finset (Fin b)).card := by
            rw [Finset.card_pair hzi.1]
        _ ≤ (both (lay S i) P ∩ both (lay S j) P).card := Finset.card_le_card hsub
    omega
  calc ∑ k ∈ F, ((both (lay S k) P).card - 1)
      = ∑ k ∈ F, ((both (lay S k) P).erase y).card := hterm
    _ = (F.biUnion fun k => (both (lay S k) P).erase y).card :=
        (Finset.card_biUnion hpd).symm
    _ ≤ (univ.erase y : Finset (Fin b)).card := by
        refine Finset.card_le_card ?_
        intro z hz
        rw [Finset.mem_biUnion] at hz
        obtain ⟨k, _, hk⟩ := hz
        rw [Finset.mem_erase] at hk ⊢
        exact ⟨hk.1, Finset.mem_univ z⟩
    _ = b - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]

theorem bk_two_three (S : Finset (Fin 3 × Fin 5 × Fin 6)) (hS : ¬ HasBox3 S) (h : S.card = 66)
    (P : Finset (Fin 3)) (hP : P ∈ powersetCard 2 (univ : Finset (Fin 3))) (k : Fin 6) :
    (both (lay S k) P).card = 2 ∨ (both (lay S k) P).card = 3 := by
  obtain ⟨_, htight⟩ := block_tight S hS h k
  exact (tight_35 (lay S k) htight).2 P hP

theorem choose_of_two_three {n : ℕ} (h : n = 2 ∨ n = 3) :
    n.choose 2 = 1 + 2 * (if n = 3 then 1 else 0) := by
  rcases h with rfl | rfl <;> decide

theorem sum_pairs_eq (S : Finset (Fin 3 × Fin 5 × Fin 6)) (hS : ¬ HasBox3 S) (h : S.card = 66) :
    ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), ∑ k, (both (lay S k) P).card.choose 2 = 30 := by
  have hinner : ∀ k : Fin 6, ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)),
      (both (lay S k) P).card.choose 2 = 5 := by
    intro k
    obtain ⟨hcard, htight⟩ := block_tight S hS h k
    have hrw : (rects (lay S k)).card
        = ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), (both (lay S k) P).card.choose 2 :=
      card_rects_eq_sum_choose_both _
    omega
  calc ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), ∑ k, (both (lay S k) P).card.choose 2
      = ∑ k, ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)),
          (both (lay S k) P).card.choose 2 := by rw [Finset.sum_comm]
    _ = ∑ k : Fin 6, 5 := by
        apply Finset.sum_congr rfl
        intro k _
        exact hinner k
    _ = 30 := by simp

theorem pair_eq_ten (S : Finset (Fin 3 × Fin 5 × Fin 6)) (hS : ¬ HasBox3 S) (h : S.card = 66)
    (P : Finset (Fin 3)) (hP : P ∈ powersetCard 2 (univ : Finset (Fin 3))) :
    ∑ k, (both (lay S k) P).card.choose 2 = 10 := by
  have hle : ∀ Q ∈ powersetCard 2 (univ : Finset (Fin 3)),
      ∑ k, (both (lay S k) Q).card.choose 2 ≤ 10 := fun Q hQ => sum_choose_both_le S hS Q hQ
  have hsum : ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 3)), ∑ k,
        (both (lay S k) Q).card.choose 2
      = ∑ _Q ∈ powersetCard 2 (univ : Finset (Fin 3)), (10 : ℕ) := by
    rw [sum_pairs_eq S hS h, Finset.sum_const, Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    decide
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum) P hP

/-- 10g: every two rows share 3 columns in exactly two layers. -/
theorem two_threes (S : Finset (Fin 3 × Fin 5 × Fin 6)) (hS : ¬ HasBox3 S) (h : S.card = 66)
    (P : Finset (Fin 3)) (hP : P ∈ powersetCard 2 (univ : Finset (Fin 3))) :
    (univ.filter (fun k => (both (lay S k) P).card = 3)).card = 2 := by
  have h10 : ∑ k, (both (lay S k) P).card.choose 2 = 10 := pair_eq_ten S hS h P hP
  have hrw : ∑ k, (both (lay S k) P).card.choose 2
      = ∑ k ∈ (univ : Finset (Fin 6)),
          (1 + 2 * (if (both (lay S k) P).card = 3 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro k _
    exact choose_of_two_three (bk_two_three S hS h P hP k)
  rw [hrw, Finset.sum_add_distrib] at h10
  have hc6 : ∑ k ∈ (univ : Finset (Fin 6)), (1 : ℕ) = 6 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  have hmul : ∑ k ∈ (univ : Finset (Fin 6)),
      (2 * (if (both (lay S k) P).card = 3 then 1 else 0))
      = 2 * ∑ k ∈ (univ : Finset (Fin 6)),
        if (both (lay S k) P).card = 3 then 1 else 0 := by
    rw [← Finset.mul_sum]
  have hfilter : ∑ k ∈ (univ : Finset (Fin 6)),
      (if (both (lay S k) P).card = 3 then 1 else 0)
      = (univ.filter (fun k => (both (lay S k) P).card = 3)).card := by
    rw [← Finset.card_filter]
  rw [hc6, hmul, hfilter] at h10
  omega

/-- 10h: those two layers together contain every column. -/
theorem in_a_three (S : Finset (Fin 3 × Fin 5 × Fin 6)) (hS : ¬ HasBox3 S) (h : S.card = 66)
    (P : Finset (Fin 3)) (hP : P ∈ powersetCard 2 (univ : Finset (Fin 3))) (y : Fin 5) :
    ∃ k, (both (lay S k) P).card = 3 ∧ y ∈ both (lay S k) P := by
  classical
  obtain ⟨k, k', hne, hf⟩ :=
    Finset.card_eq_two.mp (two_threes S hS h P hP)
  have hk3 : (both (lay S k) P).card = 3 := by
    have hkm : k ∈ univ.filter (fun j => (both (lay S j) P).card = 3) := by
      rw [hf, Finset.mem_insert]
      exact Or.inl rfl
    exact (Finset.mem_filter.mp hkm).2
  have hk'3 : (both (lay S k') P).card = 3 := by
    have hkm : k' ∈ univ.filter (fun j => (both (lay S j) P).card = 3) := by
      rw [hf, Finset.mem_insert]
      exact Or.inr (Finset.mem_singleton.mpr rfl)
    exact (Finset.mem_filter.mp hkm).2
  have hle1 : (both (lay S k) P ∩ both (lay S k') P).card ≤ 1 :=
    both_inter S hS P hP hne
  have h₁ := Finset.card_union_add_card_inter (both (lay S k) P) (both (lay S k') P)
  have hge : (both (lay S k) P ∪ both (lay S k') P).card ≥ 5 := by omega
  have huni : both (lay S k) P ∪ both (lay S k') P = univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [show (univ : Finset (Fin 5)).card = 5 from by decide]
      omega)
  have hy : y ∈ both (lay S k) P ∪ both (lay S k') P := by rw [huni]; exact Finset.mem_univ y
  rcases Finset.mem_union.mp hy with h | h
  · exact ⟨k, hk3, h⟩
  · exact ⟨k', hk'3, h⟩

/-- 10i -/
theorem layers_through_le (S : Finset (Fin 3 × Fin 5 × Fin 6)) (hS : ¬ HasBox3 S) (h : S.card = 66)
    (P : Finset (Fin 3)) (hP : P ∈ powersetCard 2 (univ : Finset (Fin 3))) (y : Fin 5) :
    (univ.filter (fun k => y ∈ both (lay S k) P)).card ≤ 3 := by
  classical
  obtain ⟨k₀, hk₀3, hky⟩ := in_a_three S hS h P hP y
  have hbnd : ∑ k ∈ univ.filter (fun j => y ∈ both (lay S j) P),
      ((both (lay S k) P).card - 1) ≤ 4 := sum_both_sub_one_le S hS P hP y
  have hmem : k₀ ∈ univ.filter (fun j => y ∈ both (lay S j) P) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hky⟩
  rw [← Finset.add_sum_erase _ _ hmem] at hbnd
  have hk0 : ((both (lay S k₀) P).card - 1) = 2 := by omega
  have hrst : ∑ k ∈ (univ.filter fun j => y ∈ both (lay S j) P).erase k₀, 1 ≤
      ∑ k ∈ (univ.filter fun j => y ∈ both (lay S j) P).erase k₀,
        ((both (lay S k) P).card - 1) := by
    apply Finset.sum_le_sum
    intro k hk
    have hle : (both (lay S k) P).card = 2 ∨ (both (lay S k) P).card = 3 :=
      bk_two_three S hS h P hP k
    omega
  have hgoal : ((univ.filter fun j => y ∈ both (lay S j) P)).card ≤ 3 := by
    have hrst' : ((univ.filter fun j => y ∈ both (lay S j) P).erase k₀).card ≤
        ∑ k ∈ (univ.filter fun j => y ∈ both (lay S j) P).erase k₀,
          ((both (lay S k) P).card - 1) := by
      rw [Finset.card_eq_sum_ones]
      exact hrst
    have h₁ : (((univ.filter fun j => y ∈ both (lay S j) P)).erase k₀).card =
        ((univ.filter fun j => y ∈ both (lay S j) P)).card - 1 := by
      rw [Finset.card_erase_of_mem hmem]
    omega
  exact hgoal

/-- 10j: count pairs of rows inside column `y`, in two ways. -/
theorem sum_layers_through {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (y : Fin b) :
    ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
      (univ.filter (fun k => y ∈ both (lay S k) P)).card =
    ∑ k, (col (lay S k) y).card.choose 2 := by
  classical
  have hL : ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
      (univ.filter fun k => y ∈ both (lay S k) P).card =
      ∑ k ∈ univ, ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
        if y ∈ both (lay S k) P then 1 else 0 := by
    calc ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
          (univ.filter fun k => y ∈ both (lay S k) P).card
        = ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
            ∑ k ∈ univ, if y ∈ both (lay S k) P then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro P _
          rw [Finset.card_filter]
      _ = ∑ k ∈ univ, ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
            if y ∈ both (lay S k) P then 1 else 0 := by
          rw [Finset.sum_comm]
  have hinner : ∀ k ∈ (univ : Finset (Fin c)), ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
      (if y ∈ both (lay S k) P then 1 else 0) = (powersetCard 2 (col (lay S k) y)).card := by
    intro k _
    have hsum : ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
        (if y ∈ both (lay S k) P then 1 else 0) =
        ((powersetCard 2 (univ : Finset (Fin a))).filter
          fun P => y ∈ both (lay S k) P).card := by rw [Finset.card_filter]
    have hfil : (powersetCard 2 (univ : Finset (Fin a))).filter
        (fun P => y ∈ both (lay S k) P) = powersetCard 2 (col (lay S k) y) := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hPu, hPc⟩, hy⟩
        refine ⟨?_, hPc⟩
        intro x hx
        exact mem_col.mpr (mem_both.mp hy x hx)
      · rintro ⟨hsub, hPc⟩
        refine ⟨⟨fun z _ => Finset.mem_univ _, hPc⟩, ?_⟩
        rw [mem_both]
        intro x hx
        exact mem_col.mp (hsub hx)
    rw [hsum, hfil]
  calc ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
        (univ.filter fun k => y ∈ both (lay S k) P).card
      = ∑ k ∈ univ, ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
          if y ∈ both (lay S k) P then 1 else 0 := hL
    _ = ∑ k ∈ univ, (powersetCard 2 (col (lay S k) y)).card := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hinner k hk
    _ = ∑ k, (col (lay S k) y).card.choose 2 := by
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.card_powersetCard 2 (col (lay S k) y)

/-- Helper: in a tight layer every column has choose-2 equal to one or three. -/
theorem full_le_one (S : Finset (Fin 3 × Fin 5 × Fin 6)) (hS : ¬ HasBox3 S) (h : S.card = 66)
    (y : Fin 5) : (univ.filter (fun k => (col (lay S k) y).card = 3)).card ≤ 1 := by
  classical
  have hsum : ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)),
      (univ.filter fun k => y ∈ both (lay S k) P).card ≤ 9 := by
    calc ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)),
          (univ.filter fun k => y ∈ both (lay S k) P).card
        ≤ ∑ P ∈ powersetCard 2 (univ : Finset (Fin 3)), 3 := by
          apply Finset.sum_le_sum
          intro P hP
          exact layers_through_le S hS h P hP y
      _ = 9 := by decide
  have hbnd : ∑ k, (col (lay S k) y).card.choose 2 ≤ 9 := by
    rw [← sum_layers_through]
    exact hsum
  have hterm : ∑ k, (col (lay S k) y).card.choose 2 =
      ∑ k, (1 + 2 * (if (col (lay S k) y).card = 3 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro k _
    have hc : (col (lay S k) y).card = 2 ∨ (col (lay S k) y).card = 3 := by
      obtain ⟨_, htight⟩ := block_tight S hS h k
      exact (tight_35 (lay S k) htight).1 y
    rcases hc with h | h <;> rw [h] <;> decide
  rw [hterm, Finset.sum_add_distrib] at hbnd
  have hconst : ∑ k ∈ univ, (2 * (if (col (lay S k) y).card = 3 then 1 else 0)) =
      2 * ((univ.filter fun k => (col (lay S k) y).card = 3)).card := by
    rw [← Finset.mul_sum]
    congr 1
    exact (Finset.card_filter _ _).symm
  have hone : ∑ k ∈ (univ : Finset (Fin 6)), 1 = 6 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  rw [hone, hconst] at hbnd
  omega

theorem one_full (S : Finset (Fin 3 × Fin 5 × Fin 6)) (hS : ¬ HasBox3 S) (h : S.card = 66)
    (k : Fin 6) : ∑ y, (if (col (lay S k) y).card = 3 then 1 else 0) = 1 := by
  classical
  obtain ⟨hcard11, htight⟩ := block_tight S hS h k
  have hcols : ∀ y ∈ (univ : Finset (Fin 5)),
      (col (lay S k) y).card = 2 + (if (col (lay S k) y).card = 3 then 1 else 0) := by
    intro y _
    have hc : (col (lay S k) y).card = 2 ∨ (col (lay S k) y).card = 3 :=
      (tight_35 (lay S k) htight).1 y
    rcases hc with h | h <;> rw [h] <;> decide
  have hsum : ∑ y ∈ (univ : Finset (Fin 5)), (col (lay S k) y).card = 11 := by
    rw [← card_eq_sum_col]
    exact hcard11
  have h1 : ∑ y ∈ (univ : Finset (Fin 5)), (col (lay S k) y).card =
      ∑ y ∈ (univ : Finset (Fin 5)),
        (2 + if (col (lay S k) y).card = 3 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    exact hcols y (Finset.mem_univ y)
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ y ∈ (univ : Finset (Fin 5)), (2 : ℕ) = 10 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  rw [h2] at h1
  omega

/-- 10l -/
theorem lim_3_5_6 : Lim 3 5 6 65 := by
  intro S hS
  have hlim : Lim 3 5 6 66 :=
    lim_count (a := 3) (b := 5) (c := 6) 2 2 66 (by decide)
  have hle : S.card ≤ 66 := hlim S hS
  by_contra hne
  have h66 : S.card = 66 := by omega
  classical
  -- Sum over columns of the number of full columns.
  have hsumcol : ∑ y ∈ (univ : Finset (Fin 5)),
      ((univ.filter fun k => (col (lay S k) y).card = 3)).card = 6 := by
    calc ∑ y ∈ (univ : Finset (Fin 5)),
          ((univ.filter fun k => (col (lay S k) y).card = 3)).card
        = ∑ y ∈ (univ : Finset (Fin 5)),
            ∑ k, (if (col (lay S k) y).card = 3 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.card_filter]
      _ = ∑ k, ∑ y ∈ (univ : Finset (Fin 5)),
            (if (col (lay S k) y).card = 3 then 1 else 0) := by
        rw [Finset.sum_comm]
      _ = ∑ k, 1 := by
          apply Finset.sum_congr rfl
          intro k _
          exact one_full S hS h66 k
      _ = 6 := by decide
  -- But each column contributes at most 1.
  have hlecol : ∑ y ∈ (univ : Finset (Fin 5)),
      ((univ.filter fun k => (col (lay S k) y).card = 3)).card ≤ 5 := by
    calc _ ≤ ∑ y ∈ (univ : Finset (Fin 5)), 1 := by
          apply Finset.sum_le_sum
          intro y _
          exact full_le_one S hS h66 y
      _ = 5 := by decide
  omega

/-- 6 layers of a 3 × 5 base; bit `5 * x + y` of a number is cell `(x, y)`. -/
def layers356 : List ℕ := [19965, 26364, 30415, 7643, 16314, 31607]

set_option maxRecDepth 1000000 in
theorem check356 : layers356.length = 6 ∧ goodList 3 5 layers356 = true ∧
    (layers356.map (cells 3 5)).sum = 65 := by decide +kernel

/-- 10m -/
theorem sizes3_3_5_6 : IsGreatest (Sizes3 3 5 6) 65 := by
  obtain ⟨h1, h2, h3⟩ := check356
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_3_5_6 S hS

end TallBox.Mid
