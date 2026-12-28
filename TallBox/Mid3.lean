import TallBox.Mid2

/-! Steps for the 4 × 4 × 7 block. Statements by Claude, proofs by Clyde. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- 11a -/
theorem lim_4_5_6 : Lim 4 5 6 86 := by
  have h1 : Lim 5 6 3 65 := lim_rot (M := 65) lim_3_5_6
  have h2 : Lim 5 6 4 86 :=
    lim_shave h1 (by decide)
  exact lim_rot (lim_rot h2)

/-- 11b: the counting bound (`t = 2`, `u = 1`) for a 4 × 4 layer. -/
theorem two_mul_card_44 (A : Finset (Fin 4 × Fin 4)) : 2 * A.card ≤ (rects A).card + 18 := by
  have h := count_layer A 2 1
  have hc1 : Nat.choose 4 2 = 6 := by decide
  have hc2 : Nat.choose (1 + 1) 2 = 1 := by decide
  have hc3 : Nat.choose (2 + 1) 2 = 3 := by decide
  simp only [hc1, hc2, hc3] at h
  omega

/-- 11c: a layer that reaches this bound has at most 12 cells. -/
theorem card_le_twelve (A : Finset (Fin 4 × Fin 4)) (h : 2 * A.card = (rects A).card + 18) :
    A.card ≤ 12 := by
  have hc := count_layer A 2 2
  have hc1 : Nat.choose 4 2 = 6 := by decide
  have hc2 : Nat.choose (2 + 1) 2 = 3 := by decide
  simp only [hc1, hc2] at hc
  omega

/-- 11d: with 81 cells in 7 layers, every layer reaches the bound. -/
theorem block_tight_447 (S : Finset (Fin 4 × Fin 4 × Fin 7)) (hS : ¬ HasBox3 S) (h : S.card = 81) :
    ∀ k, 2 * (lay S k).card = (rects (lay S k)).card + 18 := by
  have hle : ∀ k ∈ (univ : Finset (Fin 7)),
      2 * (lay S k).card ≤ (rects (lay S k)).card + 18 := by
    intro k _
    exact two_mul_card_44 (lay S k)
  have hsumle : ∑ k, (2 * (lay S k).card)
      ≤ ∑ k ∈ (univ : Finset (Fin 7)), ((rects (lay S k)).card + 18) :=
    Finset.sum_le_sum hle
  have hA : ∑ k, (2 * (lay S k).card) = 162 := by
    rw [← Finset.mul_sum, ← card_eq_sum_lay, h]
    rfl
  have hB : ∑ k ∈ (univ : Finset (Fin 7)), ((rects (lay S k)).card + 18)
      = ∑ k ∈ (univ : Finset (Fin 7)), (rects (lay S k)).card + 126 := by
    rw [Finset.sum_add_distrib]
    have hc : ∑ _k ∈ (univ : Finset (Fin 7)), (18 : ℕ) = 7 * 18 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hc]
  have hC : ∑ k ∈ (univ : Finset (Fin 7)), (rects (lay S k)).card ≤ 36 := by
    have hs := sum_rects_le S hS
    have hc1 : Nat.choose 4 2 = 6 := by decide
    rw [hc1] at hs
    omega
  -- Now everything is squeezed: 162 ≤ ∑ r + 126 ≤ 36 + 126 = 162.
  have heq : ∑ k, (2 * (lay S k).card)
      = ∑ k ∈ (univ : Finset (Fin 7)), ((rects (lay S k)).card + 18) := by
    rw [hA, hB]
    omega
  exact fun k =>
    (Finset.sum_eq_sum_iff_of_le hle).mp heq k (Finset.mem_univ k)

/-- 11e -/
theorem sum_rects_447 (S : Finset (Fin 4 × Fin 4 × Fin 7)) (hS : ¬ HasBox3 S) (h : S.card = 81) :
    ∑ k, (rects (lay S k)).card = 36 := by
  have hbt := block_tight_447 S hS h
  have hle : ∀ k ∈ (univ : Finset (Fin 7)),
      (rects (lay S k)).card ≤ (rects (lay S k)).card + 18 := by
    intro k _
    exact Nat.le_add_right _ _
  -- From block_tight_447: 2 * ∑ |A_k| = ∑ r + 7 * 18.
  have hsum : ∑ k, (2 * (lay S k).card)
      = ∑ k ∈ (univ : Finset (Fin 7)), ((rects (lay S k)).card + 18) :=
    Finset.sum_congr rfl fun k _ => hbt k
  have hA : ∑ k, (2 * (lay S k).card) = 2 * S.card := by
    rw [← Finset.mul_sum, ← card_eq_sum_lay]
  have hB : ∑ k ∈ (univ : Finset (Fin 7)), ((rects (lay S k)).card + 18)
      = ∑ k ∈ (univ : Finset (Fin 7)), (rects (lay S k)).card + 126 := by
    rw [Finset.sum_add_distrib]
    have hc : ∑ _k ∈ (univ : Finset (Fin 7)), (18 : ℕ) = 7 * 18 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hc]
  have hS' : S.card = 81 := h
  rw [hA, hB] at hsum
  omega

/-- 11f: every rectangle of the base is filled in some layer. -/
theorem rect_covered (S : Finset (Fin 4 × Fin 4 × Fin 7)) (hS : ¬ HasBox3 S) (h : S.card = 81)
    (P Q : Finset (Fin 4)) (hP : P.card = 2) (hQ : Q.card = 2) :
    ∃ k, (P, Q) ∈ rects (lay S k) := by
  have hpd : ((univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint
      (fun k => rects (lay S k)) := by
    intro i _ j _ hij
    exact rects_disjoint S hS hij
  have hU : ((univ : Finset (Fin 7)).biUnion (fun k => rects (lay S k))).card = 36 :=
    (Finset.card_biUnion hpd).trans (sum_rects_447 S hS h)
  have hsub : (univ : Finset (Fin 7)).biUnion (fun k => rects (lay S k))
      ⊆ powersetCard 2 (univ : Finset (Fin 4)) ×ˢ powersetCard 2 (univ : Finset (Fin 4)) := by
    intro R hR
    rw [Finset.mem_biUnion] at hR
    obtain ⟨k, _, hk⟩ := hR
    rw [rects, Finset.mem_filter] at hk
    exact hk.1
  have hpow : (powersetCard 2 (univ : Finset (Fin 4)) ×ˢ
      powersetCard 2 (univ : Finset (Fin 4))).card = 36 := by
    have hc2 : Nat.choose 4 2 = 6 := by decide
    simp only [Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, hc2]
  have hkey : (univ : Finset (Fin 7)).biUnion (fun k => rects (lay S k))
      = powersetCard 2 (univ : Finset (Fin 4)) ×ˢ
        powersetCard 2 (univ : Finset (Fin 4)) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hU, hpow])
  have hmem : (P, Q) ∈ (powersetCard 2 (univ : Finset (Fin 4)) ×ˢ
      powersetCard 2 (univ : Finset (Fin 4))) := by
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hP⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ⟩
  rw [← hkey] at hmem
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨k, _, hk⟩ := hmem
  exact ⟨k, hk⟩

/-- 11g: some layer has 12 cells. -/
theorem exists_twelve (S : Finset (Fin 4 × Fin 4 × Fin 7)) (hS : ¬ HasBox3 S) (h : S.card = 81) :
    ∃ k, (lay S k).card = 12 := by
  by_contra hcontra
  simp only [not_exists] at hcontra
  -- Each layer is tight, hence has at most 12 cells; without 12, at most 11.
  have hle : ∀ k ∈ (univ : Finset (Fin 7)), (lay S k).card ≤ 11 := by
    intro k _
    have hc := card_le_twelve (lay S k) (block_tight_447 S hS h k)
    by_cases hcase : (lay S k).card = 12
    · exact absurd hcase (hcontra k)
    · omega
  have hsum := Finset.sum_le_sum hle
  -- ∑ |A_k| ≤ 7 * 11 = 77, but the sum equals S.card = 81.
  have hc : ∑ _k ∈ (univ : Finset (Fin 7)), (11 : ℕ) = 77 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hc] at hsum
  have heq : ∑ k ∈ (univ : Finset (Fin 7)), (lay S k).card = 81 := by
    rw [← card_eq_sum_lay, h]
  omega

/-- 11h: a layer with 12 cells that reaches the bound has exactly one empty cell in every column. -/
theorem col_three_of_twelve (A : Finset (Fin 4 × Fin 4)) (h : 2 * A.card = (rects A).card + 18)
    (h12 : A.card = 12) (y : Fin 4) : (col A y).card = 3 := by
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
  -- Inequality B: 2 ∑ d_P ≤ r + 18.
  have hLeB : 2 * (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card) ≤
      (rects A).card + 18 := by
    calc 2 * (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card)
        = ∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), 2 * (both A P).card := by rw [← mul_sum]
      _ ≤ ∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), ((both A P).card.choose 2 + 3) :=
          sum_le_sum fun P _ => two_mul_le_choose_two_add_three (both A P).card
      _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card.choose 2) +
            ∑ _P ∈ powersetCard 2 (univ : Finset (Fin 4)), (3 : ℕ) := by
          rw [show (fun P => (both A P).card.choose 2 + 3)
                = (fun P => (both A P).card.choose 2) + fun _ => (3 : ℕ) from by ext; simp]
          exact Finset.sum_add_distrib
      _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (both A P).card.choose 2) +
            (powersetCard 2 (univ : Finset (Fin 4))).card * 3 := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ = (rects A).card + 18 := by
          rw [hrw, hPC]
  -- The chain 2|A| ≤ ∑ d_P + 12 and 2 ∑ d_P ≤ r + 18 = 2|A| is tight.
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
  -- The four columns sum to |A| = 12, so each has exactly 3.
  have hle : ∀ z ∈ (univ : Finset (Fin 4)), (col A z).card ≤ 3 := by
    intro z _hz
    rcases hcol z (Finset.mem_univ z) with hz | hz <;> omega
  have hsumle : ∑ w ∈ (univ : Finset (Fin 4)), (col A w).card ≤
      ∑ _w ∈ (univ : Finset (Fin 4)), (3 : ℕ) := sum_le_sum fun z _ => hle z (Finset.mem_univ z)
  have hconst : ∑ _z ∈ (univ : Finset (Fin 4)), (3 : ℕ) = 12 := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hy3 : (col A y).card = 3 := by
    rcases hcol y (Finset.mem_univ y) with h2 | h3
    · exfalso
      have hlt : ∑ z ∈ (univ : Finset (Fin 4)), (col A z).card <
          ∑ _z ∈ (univ : Finset (Fin 4)), (3 : ℕ) :=
        Finset.sum_lt_sum (f := fun z => (col A z).card)
          (g := fun _ => (3 : ℕ))
          (fun w _ => hle w (Finset.mem_univ w)) ⟨y, Finset.mem_univ y, by rw [h2]; decide⟩
      rw [hsumk] at hlt
      rw [hconst] at hlt
      rw [h12] at hlt
      omega
    · exact h3
  exact hy3

end TallBox.Mid
