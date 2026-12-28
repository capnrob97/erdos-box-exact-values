import TallBox.Thin1

/-! Thin blocks: when is the simple limit exact, and a formula for infinitely many blocks.
Statements by Claude, proofs by Clyde. The inequality, and the idea of best layers that do not
overlap, are due to Mulrenin and Nagle (2024); the flat limit is due to Kovari, Sos and Turan (1954). -/

open Finset

namespace TallBox.Thin

/-- `n` layers without a rectangle, each with `z` cells, no two of them with a common cell. -/
def Packing (b c z n : ℕ) : Prop :=
  ∃ R : Fin n → Finset (Fin b × Fin c),
    (∀ i, ¬ HasRect (R i)) ∧ (∀ i, (R i).card = z) ∧ ∀ i j, i ≠ j → Disjoint (R i) (R j)


/-- A two-element subset of `Fin a` is an unordered pair of distinct layers. -/
theorem card_pair2 (a : ℕ) : Fintype.card {P : Finset (Fin a) // P.card = 2} = a.choose 2 := by
  classical
  have e : {P : Finset (Fin a) // P.card = 2} ≃ {P // P ∈ powersetCard 2 (univ : Finset (Fin a))} :=
    ⟨fun P => ⟨P.val, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, P.property⟩⟩,
     fun P => ⟨P.val, (Finset.mem_powersetCard.1 P.prop).2⟩,
     fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The bijection between pairs of layers and the indices of the packing. -/
noncomputable def pairEquiv (a : ℕ) : {P : Finset (Fin a) // P.card = 2} ≃ Fin (a.choose 2) :=
  Fintype.equivOfCardEq ((card_pair2 a).trans (Fintype.card_fin _).symm)

theorem exact_of_packing {a b c z : ℕ} (ha : 1 ≤ a) (h : Packing b c z (a.choose 2)) :
    b * c + a.choose 2 * z ∈ Sizes3 a b c := by
  obtain ⟨R, hRnr, hRcard, hRdisj⟩ := h
  have ha0 : 0 < a := by omega
  classical
  -- decode each index into its pair of layers {f i, g i}
  have hex : ∀ i : Fin (a.choose 2), ∃ u v : Fin a, u ≠ v ∧ ((pairEquiv a).symm i).val = {u, v} := by
    intro i
    obtain ⟨u, v, huv, hu⟩ := Finset.card_eq_two.1 (((pairEquiv a).symm i).property)
    exact ⟨u, v, huv, hu⟩
  choose f g hf hg using hex
  -- the position sets are pairwise disjoint: each position has at most one index
  have hRdisj' : ∀ {i j : Fin (a.choose 2)} {p}, p ∈ R i → p ∈ R j → i = j := by
    intro i j p hi hj
    by_cases hij : i = j
    · exact hij
    · exfalso
      exact (Finset.disjoint_left.mp (hRdisj i j hij) hi) hj
  -- U: the positions covered by some R_i; every other position goes into layer 0 only
  set U : Finset (Fin b × Fin c) := univ.biUnion R with hUdef
  have hmemU : ∀ (p : Fin b × Fin c), p ∈ U ↔ ∃ i, p ∈ R i := by
    intro p
    simp only [hUdef, mem_biUnion]
    constructor
    · rintro ⟨i, _, hip⟩; exact ⟨i, hip⟩
    · rintro ⟨i, hip⟩; exact ⟨i, Finset.mem_univ i, hip⟩
  -- S: a position p in R_i goes into both layers f i and g i; free positions go into layer 0 only
  set S : Finset (Fin a × Fin b × Fin c) :=
    univ.filter fun q =>
      (∃ i, (q.1 = f i ∨ q.1 = g i) ∧ q.2 ∈ R i) ∨
      (¬ (∃ i, q.2 ∈ R i) ∧ q.1 = ⟨0, ha0⟩) with hSdef
  have hmem : ∀ (x : Fin a) (p : Fin b × Fin c), ((x, p) ∈ S) ↔
      ((∃ i, (x = f i ∨ x = g i) ∧ p ∈ R i) ∨ (¬ (∃ i, p ∈ R i) ∧ x = ⟨0, ha0⟩)) := by
    intro x p
    simp only [hSdef, mem_filter, mem_univ, true_and]
  -- Lemma (A): a cell of S over a covered position pins down the index. Two cells over the
  -- SAME position carry the same index by disjointness; that is Claude's hint for the corners.
  have hcov : ∀ (x : Fin a) (p : Fin b × Fin c), (x, p) ∈ S → (∃ i, p ∈ R i) →
      ∃ i, (x = f i ∨ x = g i) ∧ p ∈ R i := by
    intro x p hx hcov'
    rcases (hmem x p).mp hx with ⟨i, hxi, hip⟩ | ⟨hneg, _⟩
    · exact ⟨i, hxi, hip⟩
    · exact absurd hcov' hneg
  -- column cardinalities: exactly 2 over U, exactly 1 elsewhere
  have hcol : ∀ p : Fin b × Fin c, (col S p).card =
      if ∃ i, p ∈ R i then 2 else 1 := by
    intro p
    by_cases hexists : ∃ i, p ∈ R i
    · obtain ⟨i, hi⟩ := hexists
      have hcolS : col S p = {f i, g i} := by
        ext x
        simp only [col, mem_filter, mem_univ, true_and, hmem]
        constructor
        · rintro (⟨j, hjx, hjp⟩ | ⟨hneg', hx0⟩)
          · have hij : j = i := hRdisj' hjp hi
            rw [hij] at hjx
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hjx
          · exact absurd ⟨i, hi⟩ hneg'
        · intro hx
          have hx' : x = f i ∨ x = g i := by
            simpa using hx
          rcases hx' with rfl | rfl
          · exact Or.inl ⟨i, Or.inl rfl, hi⟩
          · exact Or.inl ⟨i, Or.inr rfl, hi⟩
      have hite : (if ∃ k, p ∈ R k then (2 : ℕ) else 1) = 2 :=
        if_pos ⟨i, hi⟩
      rw [hcolS, hite]
      exact Finset.card_pair (hf i)
    · have hcolS : col S p = {⟨0, ha0⟩} := by
        ext x
        simp only [col, mem_filter, mem_univ, true_and, hmem, Finset.mem_singleton]
        constructor
        · rintro (⟨i, _, hip⟩ | ⟨hneg', hx0⟩)
          · exact absurd ⟨i, hip⟩ hexists
          · exact hx0
        · intro hx
          subst hx
          exact Or.inr ⟨hexists, rfl⟩
      have hite : (if ∃ k, p ∈ R k then (2 : ℕ) else 1) = 1 :=
        if_neg hexists
      rw [hcolS, hite]
      exact Finset.card_singleton _
  -- total count via card_eq_sum_col
  have hsum : S.card = ∑ p : Fin b × Fin c, (if ∃ i, p ∈ R i then (2 : ℕ) else 1) := by
    rw [card_eq_sum_col]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact hcol p
  -- split the sum: covered positions contribute 2, free ones 1; total = b*c + |U|
  have hsplit : ∑ p : Fin b × Fin c, (if ∃ i, p ∈ R i then (2 : ℕ) else 1) =
      b * c + U.card := by
    have hpw : ∀ p : Fin b × Fin c, (if ∃ i, p ∈ R i then (2 : ℕ) else 1) =
        1 + (if p ∈ U then (1 : ℕ) else 0) := by
      intro p
      by_cases hex : ∃ i, p ∈ R i
      · have hU' : p ∈ U := (hmemU p).2 hex
        have h1 : (if ∃ k, p ∈ R k then (2 : ℕ) else 1) = 2 :=
          if_pos hex
        have h2 : (if p ∈ U then (1 : ℕ) else 0) = 1 :=
          if_pos hU'
        rw [h1, h2]
      · have hnU : ¬ p ∈ U := fun h => hex ((hmemU p).1 h)
        have h1 : (if ∃ k, p ∈ R k then (2 : ℕ) else 1) = 1 :=
          if_neg hex
        have h2 : (if p ∈ U then (1 : ℕ) else 0) = 0 := by
          refine if_neg ?_; intro h; exact absurd h hnU
        rw [h1, h2]
    have hA : ∑ p : Fin b × Fin c, (if p ∈ U then (1 : ℕ) else 0) = U.card := by
      rw [← Finset.sum_filter]
      simp
    have hB : ∑ _p : Fin b × Fin c, (1 : ℕ) = b * c := by simp
    calc ∑ p : Fin b × Fin c, (if ∃ i, p ∈ R i then (2 : ℕ) else 1)
        = ∑ p : Fin b × Fin c, ((1 : ℕ) + if p ∈ U then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun p _ => hpw p
      _ = (∑ _p : Fin b × Fin c, (1 : ℕ))
            + ∑ p : Fin b × Fin c, (if p ∈ U then (1 : ℕ) else 0) := by
          rw [Finset.sum_add_distrib]
      _ = b * c + U.card := by rw [hB, hA]
  -- |U| = C(a,2) * z by disjointness: each R i contributes z cells, all distinct
  have hUcard : U.card = a.choose 2 * z := by
    rw [hUdef]
    have h1 : ((univ : Finset (Fin (a.choose 2))).biUnion R).card =
        ∑ i, (R i).card := by
      have hpw2 : Set.PairwiseDisjoint (↑(univ : Finset (Fin (a.choose 2))) :
          Set (Fin (a.choose 2))) R := by
        intro i _ j _ hij
        exact hRdisj _ _ hij
      exact Finset.card_biUnion hpw2
    have h2 : ∑ i : Fin (a.choose 2), (R i).card = a.choose 2 * z := by
      have hconst : ∀ i : Fin (a.choose 2), (R i).card = z := fun i => hRcard i
      rw [Finset.sum_congr rfl fun i _ => hconst i]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.cast_id]
    rw [h1, h2]
  refine ⟨S, ?_, by rw [hsum, hsplit, hUcard]⟩
  rintro ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx12, hy12, hz12,
    hm11, hm12, hm21, hm22, hm31, hm32, hm41, hm42⟩
  -- Each of the four positions is covered: if one were free then BOTH x₁ and x₂ would be
  -- layer 0, contradicting x₁ < x₂. (This is where Claude's gap gets fixed.)
  have hcov11 : ∃ i, (y₁, z₁) ∈ R i := by
    rcases (hmem x₁ (y₁, z₁)).mp hm11 with ⟨i, _, hip⟩ | ⟨hneg, hx10⟩
    · exact ⟨i, hip⟩
    · exfalso
      rcases (hmem x₂ (y₁, z₁)).mp hm31 with ⟨j, _, hjp⟩ | ⟨hneg', hx20⟩
      · exact hneg ⟨j, hjp⟩
      · rw [hx10, hx20] at hx12; exact lt_irrefl _ hx12
  have hcov12 : ∃ i, (y₁, z₂) ∈ R i := by
    rcases (hmem x₂ (y₁, z₂)).mp hm32 with ⟨i, _, hip⟩ | ⟨hneg, hx20⟩
    · exact ⟨i, hip⟩
    · exfalso
      rcases (hmem x₁ (y₁, z₂)).mp hm12 with ⟨j, _, hjp⟩ | ⟨hneg', hx10⟩
      · exact hneg ⟨j, hjp⟩
      · rw [hx10, hx20] at hx12; exact lt_irrefl _ hx12
  have hcov21 : ∃ i, (y₂, z₁) ∈ R i := by
    rcases (hmem x₁ (y₂, z₁)).mp hm21 with ⟨i, _, hip⟩ | ⟨hneg, hx10⟩
    · exact ⟨i, hip⟩
    · exfalso
      rcases (hmem x₂ (y₂, z₁)).mp hm41 with ⟨j, _, hjp⟩ | ⟨hneg', hx20⟩
      · exact hneg ⟨j, hjp⟩
      · rw [hx10, hx20] at hx12; exact lt_irrefl _ hx12
  have hcov22 : ∃ i, (y₂, z₂) ∈ R i := by
    rcases (hmem x₂ (y₂, z₂)).mp hm42 with ⟨i, _, hip⟩ | ⟨hneg, hx20⟩
    · exact ⟨i, hip⟩
    · exfalso
      rcases (hmem x₁ (y₂, z₂)).mp hm22 with ⟨j, _, hjp⟩ | ⟨hneg', hx10⟩
      · exact hneg ⟨j, hjp⟩
      · rw [hx10, hx20] at hx12; exact lt_irrefl _ hx12
  -- Claude's Lemma A: if both (x,p) and (x',p) are in S with x ≠ x', then p lies in some layer.
  -- Each corner position has cells over BOTH box layers, so each is covered;
  -- the two indices obtained at one position must be equal by disjointness of the R's.
  obtain ⟨i₁, hi₁⟩ := hcov11
  obtain ⟨i₂, hi₂⟩ := hcov12
  obtain ⟨i₃, hi₃⟩ := hcov21
  obtain ⟨i₄, hi₄⟩ := hcov22
  -- Claude's key point: each corner position has cells over BOTH box layers. Its index decodes
  -- to a pair containing both x₁ and x₂, hence exactly {x₁, x₂}; pairEquiv is injective, so
  -- all four corners share one index — and that single layer would contain the whole rectangle.
  have hp1 : ((pairEquiv a).symm i₁).val = {x₁, x₂} := by
    have hx1 : x₁ ∈ ((pairEquiv a).symm i₁).val := by
      obtain ⟨k, hki, hip⟩ := hcov x₁ (y₁, z₁) hm11 ⟨i₁, hi₁⟩
      have hki' : k = i₁ := hRdisj' hip hi₁
      subst hki'
      rw [hg]
      exact Or.elim hki (fun h => by rw [h]; simp) fun h => by rw [h]; simp
    have hx2 : x₂ ∈ ((pairEquiv a).symm i₁).val := by
      obtain ⟨k, hki, hip⟩ := hcov x₂ (y₁, z₁) hm31 ⟨i₁, hi₁⟩
      have hki' : k = i₁ := (hRdisj' hi₁ hip).symm
      subst hki'
      rw [hg]
      exact Or.elim hki (fun h => by rw [h]; simp) fun h => by rw [h]; simp
    have hsub : ({x₁, x₂} : Finset (Fin a)) ⊆ ((pairEquiv a).symm i₁).val := by
      intro w hw
      have : w = x₁ ∨ w = x₂ := by simpa using hw
      rcases this with rfl | rfl <;> assumption
    have hvcard : (((pairEquiv a).symm i₁).val).card = 2 := ((pairEquiv a).symm i₁).property
    have hxy : ({x₁, x₂} : Finset (Fin a)).card = 2 := by
      rw [card_insert_of_notMem, card_singleton]
      simpa using ne_of_lt hx12
    exact ((eq_of_subset_of_card_le hsub (by rw [hvcard, hxy])).symm)
  have hp2 : ((pairEquiv a).symm i₂).val = {x₁, x₂} := by
    have hx1 : x₁ ∈ ((pairEquiv a).symm i₂).val := by
      obtain ⟨k, hki, hip⟩ := hcov x₁ (y₁, z₂) hm12 ⟨i₂, hi₂⟩
      have hki' : k = i₂ := hRdisj' hip hi₂
      subst hki'
      rw [hg]
      exact Or.elim hki (fun h => by rw [h]; simp) fun h => by rw [h]; simp
    have hx2 : x₂ ∈ ((pairEquiv a).symm i₂).val := by
      obtain ⟨k, hki, hip⟩ := hcov x₂ (y₁, z₂) hm32 ⟨i₂, hi₂⟩
      have hki' : k = i₂ := (hRdisj' hi₂ hip).symm
      subst hki'
      rw [hg]
      exact Or.elim hki (fun h => by rw [h]; simp) fun h => by rw [h]; simp
    have hsub : ({x₁, x₂} : Finset (Fin a)) ⊆ ((pairEquiv a).symm i₂).val := by
      intro w hw
      have : w = x₁ ∨ w = x₂ := by simpa using hw
      rcases this with rfl | rfl <;> assumption
    have hvcard : (((pairEquiv a).symm i₂).val).card = 2 := ((pairEquiv a).symm i₂).property
    have hxy : ({x₁, x₂} : Finset (Fin a)).card = 2 := by
      rw [card_insert_of_notMem, card_singleton]
      simpa using ne_of_lt hx12
    exact ((eq_of_subset_of_card_le hsub (by rw [hvcard, hxy])).symm)
  have hp3 : ((pairEquiv a).symm i₃).val = {x₁, x₂} := by
    have hx1 : x₁ ∈ ((pairEquiv a).symm i₃).val := by
      obtain ⟨k, hki, hip⟩ := hcov x₁ (y₂, z₁) hm21 ⟨i₃, hi₃⟩
      have hki' : k = i₃ := hRdisj' hip hi₃
      subst hki'
      rw [hg]
      exact Or.elim hki (fun h => by rw [h]; simp) fun h => by rw [h]; simp
    have hx2 : x₂ ∈ ((pairEquiv a).symm i₃).val := by
      obtain ⟨k, hki, hip⟩ := hcov x₂ (y₂, z₁) hm41 ⟨i₃, hi₃⟩
      have hki' : k = i₃ := (hRdisj' hi₃ hip).symm
      subst hki'
      rw [hg]
      exact Or.elim hki (fun h => by rw [h]; simp) fun h => by rw [h]; simp
    have hsub : ({x₁, x₂} : Finset (Fin a)) ⊆ ((pairEquiv a).symm i₃).val := by
      intro w hw
      have : w = x₁ ∨ w = x₂ := by simpa using hw
      rcases this with rfl | rfl <;> assumption
    have hvcard : (((pairEquiv a).symm i₃).val).card = 2 := ((pairEquiv a).symm i₃).property
    have hxy : ({x₁, x₂} : Finset (Fin a)).card = 2 := by
      rw [card_insert_of_notMem, card_singleton]
      simpa using ne_of_lt hx12
    exact ((eq_of_subset_of_card_le hsub (by rw [hvcard, hxy])).symm)
  have hp4 : ((pairEquiv a).symm i₄).val = {x₁, x₂} := by
    have hx1 : x₁ ∈ ((pairEquiv a).symm i₄).val := by
      obtain ⟨k, hki, hip⟩ := hcov x₁ (y₂, z₂) hm22 ⟨i₄, hi₄⟩
      have hki' : k = i₄ := hRdisj' hip hi₄
      subst hki'
      rw [hg]
      exact Or.elim hki (fun h => by rw [h]; simp) fun h => by rw [h]; simp
    have hx2 : x₂ ∈ ((pairEquiv a).symm i₄).val := by
      obtain ⟨k, hki, hip⟩ := hcov x₂ (y₂, z₂) hm42 ⟨i₄, hi₄⟩
      have hki' : k = i₄ := (hRdisj' hi₄ hip).symm
      subst hki'
      rw [hg]
      exact Or.elim hki (fun h => by rw [h]; simp) fun h => by rw [h]; simp
    have hsub : ({x₁, x₂} : Finset (Fin a)) ⊆ ((pairEquiv a).symm i₄).val := by
      intro w hw
      have : w = x₁ ∨ w = x₂ := by simpa using hw
      rcases this with rfl | rfl <;> assumption
    have hvcard : (((pairEquiv a).symm i₄).val).card = 2 := ((pairEquiv a).symm i₄).property
    have hxy : ({x₁, x₂} : Finset (Fin a)).card = 2 := by
      rw [card_insert_of_notMem, card_singleton]
      simpa using ne_of_lt hx12
    exact ((eq_of_subset_of_card_le hsub (by rw [hvcard, hxy])).symm)
  -- All four pairs are the same subtype element; injectivity forces one common index.
  have e₁₂ : i₂ = i₁ := (pairEquiv a).symm.injective (Subtype.ext (hp2.trans hp1.symm))
  have e₃₁ : i₃ = i₁ := (pairEquiv a).symm.injective (Subtype.ext (hp3.trans hp1.symm))
  have e₄₁ : i₄ = i₁ := (pairEquiv a).symm.injective (Subtype.ext (hp4.trans hp1.symm))
  -- Rewrite the other three memberships INTO R i₁; keep all four indices alive.
  have hj2 : (y₁, z₂) ∈ R i₁ := by rw [← e₁₂]; exact hi₂
  have hj3 : (y₂, z₁) ∈ R i₁ := by rw [← e₃₁]; exact hi₃
  have hj4 : (y₂, z₂) ∈ R i₁ := by rw [← e₄₁]; exact hi₄
  -- All four corners now lie in the single layer R i₁ — a rectangle inside it.
  refine absurd (show HasRect (R i₁) from
    ⟨y₁, y₂, z₁, z₂, hy12, hz12, hi₁, hj2, hj3, hj4⟩) (hRnr i₁)


/-- For `t ≥ 3`, the pair count already exceeds `t`. -/
theorem self_le_choose_two {t : ℕ} (ht : 3 ≤ t) : t ≤ t.choose 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 3 := ⟨t - 3, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec : (k + 1 + 3).choose 2 = (k + 3) + (k + 3).choose 2 := by
      rw [show k + 1 + 3 = (k + 3) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    omega

/-- A layer count satisfying `t = C(t,2) + 1` is at most 2. -/
theorem le_two_of_eq_choose_add_one (t : ℕ) (h : t = t.choose 2 + 1) : t ≤ 2 := by
  by_contra hb
  have h3 : 3 ≤ t := by omega
  exact absurd (self_le_choose_two h3) (by omega)

/-- `common` is symmetric in the two layers. -/
theorem common_comm {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (x₁ x₂ : Fin a) :
    common S x₁ x₂ = common S x₂ x₁ := by
  ext p
  simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- Membership in `col` is membership of the pair in `S`. -/
theorem col_mem_iff {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (x : Fin a)
    (p : Fin b × Fin c) : x ∈ col S p ↔ (x, p) ∈ S := by
  simp [col]

/-- Two different pairs of distinct layers have a union of at least three elements. -/
theorem card_union_ge3 {α : Type*} [DecidableEq α] {u₁ u₂ v₁ v₂ : α}
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) (hne : ({u₁, u₂} : Finset α) ≠ {v₁, v₂}) :
    3 ≤ (({u₁, u₂} : Finset α) ∪ {v₁, v₂}).card := by
  have hA : ({u₁, u₂} : Finset α).card = 2 := Finset.card_pair hu
  have hB : ({v₁, v₂} : Finset α).card = 2 := Finset.card_pair hv
  by_contra hb
  push_neg at hb
  have hgU : 2 ≤ (({u₁, u₂} : Finset α) ∪ {v₁, v₂}).card := by
    rw [← hA]
    exact Finset.card_le_card (Finset.subset_union_left)
  have hUeqA : ({u₁, u₂} : Finset α) = ({u₁, u₂} : Finset α) ∪ {v₁, v₂} :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have hcardle : (({u₁, u₂} : Finset α) ∪ {v₁, v₂}).card ≤ ({v₁, v₂} : Finset α).card := by
    rw [hB]; omega
  have hUeqB : {v₁, v₂} = ({u₁, u₂} : Finset α) ∪ {v₁, v₂} :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right hcardle
  exact hne (hUeqA.trans hUeqB.symm)

theorem packing_of_exact {a b c z : ℕ}
    (hz : ∀ R : Finset (Fin b × Fin c), ¬ HasRect R → R.card ≤ z)
    (h : b * c + a.choose 2 * z ∈ Sizes3 a b c) : Packing b c z (a.choose 2) := by
  classical
  obtain ⟨S, hS, hScard⟩ := h
  -- every column has at most two layers, since t = C(t,2)+1 forces t ≤ 2 termwise
  have key : ∀ t : ℕ, t ≤ t.choose 2 + 1 := by
    intro t
    rcases t with _ | _ | _ | k
    · decide
    · decide
    · decide
    · show k + 3 ≤ (k + 3).choose 2 + 1
      have h : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := by
        rw [Nat.choose_succ_succ]
      have h2 : (k + 2).choose 1 = k + 2 := Nat.choose_one_right _
      omega
  have hchain : ∑ p : Fin b × Fin c, (col S p).card ≤
      (∑ p : Fin b × Fin c, (col S p).card.choose 2) + b * c := by
    calc ∑ p : Fin b × Fin c, (col S p).card
        ≤ ∑ p : Fin b × Fin c, ((col S p).card.choose 2 + 1) := by
            apply sum_le_sum; intro p _; exact key _
      _ = (∑ p : Fin b × Fin c, (col S p).card.choose 2) + ∑ p : Fin b × Fin c, 1 := by
            rw [sum_add_distrib]
      _ = (∑ p : Fin b × Fin c, (col S p).card.choose 2) + b * c := by simp
  have hpc := pair_count hz S hS
  -- the exact size forces both inequalities to be equalities, termwise
  have hSsum : S.card = ∑ p : Fin b × Fin c, (col S p).card := card_eq_sum_col S
  have hsplit : ∑ p : Fin b × Fin c, ((col S p).card.choose 2 + 1) =
      (∑ p : Fin b × Fin c, (col S p).card.choose 2) + b * c := by
    rw [sum_add_distrib]; simp
  have hsumeq : ∑ p : Fin b × Fin c, ((col S p).card.choose 2 + 1) =
      ∑ p : Fin b × Fin c, (col S p).card := by omega
  have hpow : ∀ p : Fin b × Fin c, (col S p).card = (col S p).card.choose 2 + 1 := by
    intro p
    by_contra hne
    have hlt : ∑ p : Fin b × Fin c, ((col S p).card.choose 2 + 1) >
        ∑ p : Fin b × Fin c, (col S p).card := by
      apply Finset.sum_lt_sum
      · intro q _; exact key _
      · exact ⟨p, Finset.mem_univ _, Nat.lt_of_le_of_ne (key _) hne⟩
    omega
  have hle2 : ∀ p : Fin b × Fin c, (col S p).card ≤ 2 := fun p =>
    le_two_of_eq_choose_add_one _ (hpow p)
  -- hence the pair sum equals C(a,2)*z and every `common` has exactly z positions
  have hsumC : ∑ p : Fin b × Fin c, (col S p).card.choose 2 = a.choose 2 * z := by omega
  set A : Finset (Finset (Fin a)) := powersetCard 2 univ with hAdef
  have hswap : ∑ p : Fin b × Fin c, ((A.filter fun P => P ⊆ col S p)).card =
      ∑ P ∈ A, (univ.filter fun p : Fin b × Fin c => P ⊆ col S p).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hterm : ∀ p : Fin b × Fin c, (col S p).card.choose 2 =
      ((A.filter fun P => P ⊆ col S p)).card := by
    intro p
    have hpow_eq : powersetCard 2 (col S p) = A.filter fun P => P ⊆ col S p := by
      ext P
      rw [Finset.mem_powersetCard]
      constructor
      · intro hp
        obtain ⟨hsub, hcard⟩ := hp
        exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩, hsub⟩
      · intro hP
        obtain ⟨hPA, hsub⟩ := Finset.mem_filter.1 hP
        obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.1 hPA
        exact ⟨hsub, hcard⟩
    rw [← Finset.card_powersetCard, hpow_eq]
  have hzle : ∀ P ∈ A, (univ.filter fun p : Fin b × Fin c => P ⊆ col S p).card ≤ z := by
    intro P hPA
    obtain ⟨_, h2⟩ := Finset.mem_powersetCard.1 hPA
    obtain ⟨x₁, x₂, hxne, hP⟩ := Finset.card_eq_two.1 h2
    subst hP
    have hsub : (univ.filter fun q => ({x₁, x₂} : Finset (Fin a)) ⊆ col S q) ⊆ common S x₁ x₂ := by
      intro p hp
      have hpsub : ({x₁, x₂} : Finset (Fin a)) ⊆ col S p := (Finset.mem_filter.1 hp).2
      simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact show (x₁, p) ∈ S from by simpa [col] using hpsub (Finset.mem_insert_self x₁ {x₂})
      · exact show (x₂, p) ∈ S from by
          simpa [col] using hpsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
    have hxne' : ¬(x₁ : ℕ) = (x₂ : ℕ) := fun hh => hxne (Fin.ext hh)
    have hlt : x₁ < x₂ ∨ x₂ < x₁ := Nat.ne_iff_lt_or_gt.mp hxne'
    have hcard := Finset.card_le_card hsub
    rcases hlt with hlt | hlt
    · have := hz _ (common_no_rect S hS x₁ x₂ hlt)
      omega
    · rw [common_comm] at hcard
      have := hz _ (common_no_rect S hS x₂ x₁ hlt)
      omega
  -- the total pair count is exact, so every `P ∈ A` attains its bound z
  have hsumA : ∑ P ∈ A, (univ.filter fun p : Fin b × Fin c => P ⊆ col S p).card =
      a.choose 2 * z := by
    calc ∑ P ∈ A, (univ.filter fun p : Fin b × Fin c => P ⊆ col S p).card
        = ∑ p : Fin b × Fin c, ((A.filter fun P => P ⊆ col S p)).card := hswap.symm
      _ = ∑ p : Fin b × Fin c, (col S p).card.choose 2 := sum_congr rfl (fun p _ => (hterm p).symm)
      _ = a.choose 2 * z := hsumC
  have heqP : ∀ P ∈ A, (univ.filter fun p : Fin b × Fin c => P ⊆ col S p).card = z := by
    intro P hPA
    apply Nat.le_antisymm (hzle P hPA)
    by_contra hlt
    have hsumlt : ∑ Q ∈ A, (univ.filter fun p : Fin b × Fin c => Q ⊆ col S p).card <
        a.choose 2 * z := by
      rw [← show ∑ Q ∈ A, z = a.choose 2 * z from by
          rw [Finset.sum_const]; simp [hAdef, Finset.card_powersetCard]]
      apply Finset.sum_lt_sum
      · intro Q _; exact hzle Q ‹_›
      · exact ⟨P, hPA, Nat.lt_of_not_ge hlt⟩
    omega
  -- decode each index into its pair of layers and build the packing
  have hex : ∀ i : Fin (a.choose 2), ∃ u v : Fin a, u ≠ v ∧ ((pairEquiv a).symm i).val = {u, v} := by
    intro i
    obtain ⟨u, v, huv, hu⟩ := Finset.card_eq_two.1 (((pairEquiv a).symm i).property)
    exact ⟨u, v, huv, hu⟩
  choose f g hf hg using hex
  -- the pair-filter for {f i, g i} is exactly common S (f i) (g i)
  have hPmem : ∀ i : Fin (a.choose 2), ((pairEquiv a).symm i).val ∈ A := by
    intro i
    rw [hAdef, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, ((pairEquiv a).symm i).property⟩
  have hcardP : ∀ i : Fin (a.choose 2),
      (univ.filter fun p => (((pairEquiv a).symm i).val ⊆ col S p)).card = z :=
    fun i => heqP _ (hPmem i)
  have hsetEq : ∀ i : Fin (a.choose 2), common S (f i) (g i) =
      univ.filter fun p => (((pairEquiv a).symm i).val ⊆ col S p) := by
    intro i
    rw [hg]
    ext p
    simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      rcases Finset.mem_insert.1 hq with rfl | hq'
      · exact (col_mem_iff S (f i) p).2 h1
      · rcases Finset.mem_singleton.1 hq' with rfl
        exact (col_mem_iff S (g i) p).2 h2
    · intro h
      constructor
      · have := h (Finset.mem_insert_self (f i) {g i})
        exact (col_mem_iff S (f i) p).1 this
      · have := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self (g i)))
        exact (col_mem_iff S (g i) p).1 this
  refine ⟨fun i => common S (f i) (g i), ?_, ?_, ?_⟩
  · intro i
    show ¬ HasRect (common S (f i) (g i))
    rcases Nat.lt_trichotomy (f i) (g i) with hlt | heq | hgt
    · exact common_no_rect S hS _ _ hlt
    · exfalso; exact hf i (Fin.ext heq)
    · rw [common_comm]; exact common_no_rect S hS _ _ hgt
  · intro i
    show (common S (f i) (g i)).card = z
    rw [hsetEq]
    exact hcardP i
  · intro i j hij
    show Disjoint (common S (f i) (g i)) (common S (f j) (g j))
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hp1' : ((f i, p) ∈ S ∧ (g i, p) ∈ S) := by
      simpa [common] using Finset.mem_filter.1 hp₁ |>.2
    have hp2' : ((f j, p) ∈ S ∧ (g j, p) ∈ S) := by
      simpa [common] using Finset.mem_filter.1 hp₂ |>.2
    exfalso
    -- p lies in both commons, so it has three layers: f i, g i and (if different) f j or g j
    have hcol3 : 3 ≤ (col S p).card := by
      have hsub1 : ({f i, g i} : Finset (Fin a)) ⊆ col S p := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact (col_mem_iff S (f i) p).2 hp1'.1
        · rcases Finset.mem_singleton.1 hx' with rfl
          exact (col_mem_iff S (g i) p).2 hp1'.2
      have hsub2 : ({f j, g j} : Finset (Fin a)) ⊆ col S p := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact (col_mem_iff S (f j) p).2 hp2'.1
        · rcases Finset.mem_singleton.1 hx' with rfl
          exact (col_mem_iff S (g j) p).2 hp2'.2
      by_cases hEqP : ({f i, g i} : Finset (Fin a)) = {f j, g j}
      · -- same pair: injectivity of the decoding gives i = j
        exfalso
        have hval : (((pairEquiv a).symm i) : Finset (Fin a)) =
            (((pairEquiv a).symm j) : Finset (Fin a)) := by
          rw [hg, hg, hEqP]
        have hEq : ((pairEquiv a).symm i : {P : Finset (Fin a) // P.card = 2}) =
            ((pairEquiv a).symm j : {P : Finset (Fin a) // P.card = 2}) := by
          refine Subtype.ext ?_
          simpa using hval
        exact hij (((pairEquiv a).symm).injective hEq)
      · -- different pairs: the union has ≥ 3 elements, all in col S p
        have hcardU : (({f i, g i} : Finset (Fin a)) ∪ {f j, g j}).card ≤ (col S p).card :=
          Finset.card_le_card (Finset.union_subset hsub1 hsub2)
        have hcard3 : 3 ≤ (({f i, g i} : Finset (Fin a)) ∪ {f j, g j}).card :=
          card_union_ge3 (hf i) (hf j) hEqP
        omega
    exact absurd (Nat.le_trans hcol3 (hle2 p)) (by omega)


theorem exact_iff_packing {a b c z : ℕ} (ha : 1 ≤ a)
    (hz : ∀ R : Finset (Fin b × Fin c), ¬ HasRect R → R.card ≤ z) :
    IsGreatest (Sizes3 a b c) (b * c + a.choose 2 * z) ↔ Packing b c z (a.choose 2) := by
  constructor
  · intro hG
    exact packing_of_exact hz hG.1
  · intro hP
    refine ⟨exact_of_packing ha hP, ?_⟩
    rintro n ⟨S, hS, rfl⟩
    exact card_le_pairs hz S hS

/-- Helper: `2 * C(n,2) = n*(n-1)`, proved by strong induction with Pascal's rule (no division). -/
theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | (k + 2) =>
      have hP : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, Nat.choose_succ_succ]
        -- goal: (k+1).choose 1 + (k+1).choose (Nat.succ 1) = (k+1).choose 2 + (k+1)
        rw [show Nat.succ 1 = 2 from rfl, Nat.choose_one_right]
        omega
      have hrec := ih (k + 1) (by omega)
      -- hrec : 2 * (k+1).choose 2 = (k+1) * ((k+1) - 1)
      calc 2 * (k + 2).choose 2
          = 2 * ((k + 1).choose 2 + (k + 1)) := by rw [hP]
        _ = 2 * (k + 1).choose 2 + 2 * (k + 1) := by ring
        _ = (k + 1) * ((k + 1) - 1) + 2 * (k + 1) := by rw [hrec]
        _ = (k + 2) * ((k + 2) - 1) := by
          have e1 : (k + 1) - 1 = k := by omega
          have e2 : (k + 2) - 1 = k + 1 := by omega
          rw [e1, e2]; ring

theorem tangent (q t : ℕ) : (q - 1) * t ≤ t.choose 2 + q.choose 2 := by
  -- Doubled form: 2*(q-1)*t ≤ t*(t-1) + q*(q-1), then divide back through `two_mul_choose_two`.
  have h3 : 2 * (q - 1) * t ≤ t * (t - 1) + q * (q - 1) := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; omega
    · obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
      -- goal: 2 * s * t ≤ t * (t - 1) + (s + 1) * s
      rcases le_total t s with h | h
      · obtain ⟨b, rfl⟩ : ∃ b, s = t + b := Nat.exists_eq_add_of_le h
        -- goal: 2 * (t + b) * t ≤ t * (t - 1) + (t + b + 1) * (t + b)
        rcases Nat.eq_zero_or_pos t with ht | ht
        · subst ht; omega
        · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := Nat.exists_eq_succ_of_ne_zero ht.ne'
          -- goal: 2 * (m+1+b+1-1) * (m+1) ≤ (m+1)*(m+1-1) + (m+1+b+1)*(m+1+b+1-1)
          have e1 : m + 1 - 1 = m := by omega
          have e2 : m + 1 + b + 1 - 1 = m + 1 + b := by omega
          rw [e1, e2]
          -- goal: 2 * (m+1+b) * (m+1) ≤ (m+1)*m + (m+1+b+1)*(m+1+b); RHS - LHS = b*(b+1)
          have e3 : (m + 1) * m + (m + 1 + b + 1) * (m + 1 + b)
              = 2 * (m + 1 + b) * (m + 1) + b * (b + 1) := by ring
          omega
      · obtain ⟨b, hb⟩ : ∃ b, t = s + b := ⟨t - s, by omega⟩
        subst hb
        -- goal: 2 * s * (s + b) ≤ (s + b) * (s + b - 1) + (s + 1) * s
        rcases Nat.eq_zero_or_pos s with hs | hs
        · subst hs; omega
        · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := Nat.exists_eq_succ_of_ne_zero hs.ne'
          -- goal: 2 * (m+1+1-1) * (m+1+b) ≤ (m+1+b)*(m+1+b-1) + (m+1+1)*(m+1+1-1)
          have e1 : m + 1 + 1 - 1 = m + 1 := by omega
          rw [e1]
          -- goal: 2 * (m+1) * (m+1+b) ≤ (m+1+b)*(m+1+b-1) + (m+1+1)*(m+1)
          rcases Nat.eq_zero_or_pos b with hb0 | hb0
          · subst hb0
            -- goal: 2*(m+1)*(m+1+0) ≤ (m+1+0)*((m+1)+0-1) + (m+1+1)*(m+1)
            have e2 : m + 1 + 0 - 1 = m := by omega
            rw [e2]
            -- goal now: 2*(m+1)*(m+1+0) ≤ (m+1+0)*m + (m+1+1)*(m+1); match syntax exactly
            have e3 : (m + 1 + 0) * m + (m + 1 + 1) * (m + 1)
                = 2 * (m + 1) * (m + 1 + 0) := by ring
            omega
          · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := Nat.exists_eq_succ_of_ne_zero hb0.ne'
            -- goal: 2*(m+1)*(m+1+(c+1)) ≤ (m+1+(c+1))*(m+1+(c+1)-1) + (m+1+1)*(m+1)
            have e2 : m + 1 + (c + 1) - 1 = m + (c + 1) := by omega
            rw [e2]
            -- RHS - LHS = (c+1)*c; witness:
            have e3 : (m + 1 + (c + 1)) * (m + (c + 1)) + (m + 1 + 1) * (m + 1)
                = 2 * (m + 1) * (m + 1 + (c + 1)) + (c + 1) * c := by ring
            omega
  have h1 : 2 * ((q - 1) * t) = 2 * (q - 1) * t := by ring
  have h2 : 2 * (t.choose 2 + q.choose 2) = t * (t - 1) + q * (q - 1) := by
    have ht := two_mul_choose_two t
    have hq := two_mul_choose_two q
    omega
  omega

theorem z_plane {q : ℕ} (hq : 2 ≤ q) (R : Finset (Fin (q ^ 2) × Fin (q ^ 2 + q)))
    (hR : ¬ HasRect R) : R.card ≤ q ^ 2 * (q + 1) := by
  set t : Fin (q ^ 2 + q) → ℕ := fun k => (univ.filter fun y : Fin (q ^ 2) => (y, k) ∈ R).card with htdef
  have hsum : R.card = ∑ k : Fin (q ^ 2 + q), t k := by
    calc R.card = ((univ : Finset (Fin (q ^ 2) × Fin (q ^ 2 + q))).filter fun p => p ∈ R).card := by simp
      _ = ∑ p : Fin (q ^ 2) × Fin (q ^ 2 + q), if p ∈ R then (1 : ℕ) else 0 := by rw [Finset.card_filter]
      _ = ∑ y : Fin (q ^ 2), ∑ k : Fin (q ^ 2 + q), if (y, k) ∈ R then (1 : ℕ) else 0 := Fintype.sum_prod_type _
      _ = ∑ k : Fin (q ^ 2 + q), ∑ y : Fin (q ^ 2), if (y, k) ∈ R then (1 : ℕ) else 0 := by rw [Finset.sum_comm]
      _ = ∑ k : Fin (q ^ 2 + q), t k := by
        apply sum_congr rfl; intro k _
        simp only [htdef]
        show ∑ y : Fin (q ^ 2), (if (y, k) ∈ R then (1 : ℕ) else 0)
            = ((univ.filter fun y : Fin (q ^ 2) => (y, k) ∈ R)).card
        rw [← Finset.card_filter]
  have hrp : ∑ k : Fin (q ^ 2 + q), (t k).choose 2 ≤ (q ^ 2).choose 2 := by
    have h := TallBox.Thin.rect_pairs R hR
    simpa [htdef] using h
  -- pointwise tangent, summed over the columns
  have htan : ∑ k : Fin (q ^ 2 + q), (q - 1) * t k ≤
      ∑ k : Fin (q ^ 2 + q), ((t k).choose 2 + q.choose 2) := by
    apply sum_le_sum; intro k _
    exact tangent q (t k)
  have hsplit : ∑ k : Fin (q ^ 2 + q), ((t k).choose 2 + q.choose 2) =
      (∑ k : Fin (q ^ 2 + q), (t k).choose 2) + Fintype.card (Fin (q ^ 2 + q)) * q.choose 2 := by
    rw [Finset.sum_add_distrib]
    have : ∀ s : Finset (Fin (q ^ 2 + q)), ∑ x ∈ s, q.choose 2 = s.card * q.choose 2 := by
      intro s; rw [← Nat.nsmul_eq_mul]; exact Finset.sum_const _
    rw [this, Finset.card_univ]
  have hleft : ∑ k : Fin (q ^ 2 + q), (q - 1) * t k = (q - 1) * R.card := by
    rw [← Finset.mul_sum, hsum]
  have hfintype : Fintype.card (Fin (q ^ 2 + q)) = q ^ 2 + q := by simp
  -- main chain: (q-1)*R.card ≤ C(q²,2) + (q²+q)*C(q,2)
  have hchain : (q - 1) * R.card ≤ (q ^ 2).choose 2 + (q ^ 2 + q) * q.choose 2 := by
    rw [← hleft]
    exact le_trans htan (by rw [hsplit, hfintype]; exact add_le_add_left hrp _)
  -- doubled evaluation of the right side: no division anywhere
  have hc1 : 2 * ((q ^ 2).choose 2) = q ^ 2 * (q ^ 2 - 1) := two_mul_choose_two _
  have hc2 : 2 * (q.choose 2) = q * (q - 1) := two_mul_choose_two _
  have heq : 2 * ((q ^ 2).choose 2 + (q ^ 2 + q) * q.choose 2)
      = 2 * ((q - 1) * (q ^ 2 * (q + 1))) := by
    -- first: q ≥ 1, so q^2 - 1 = (q-1)*(q+1)
    have e3 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      obtain ⟨s, hs⟩ : ∃ s, q = s + 1 := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      subst hs
      have h1 : s + 1 - 1 = s := by omega
      rw [h1]
      have h2 : (s + 1) ^ 2 - 1 = s * (s + 2) := by
        have h3 : (s + 1) ^ 2 = s * (s + 2) + 1 := by ring
        omega
      rw [h2]
    -- second: the polynomial identity, with q^2 - 1 rewritten via e3 so no subtraction remains
    have e5 : q ^ 2 * ((q - 1) * (q + 1)) + (q ^ 2 + q) * (q * (q - 1))
        = 2 * ((q - 1) * (q ^ 2 * (q + 1))) := by ring
    -- third: assemble
    have e6 : 2 * ((q ^ 2).choose 2 + (q ^ 2 + q) * q.choose 2)
        = 2 * (q ^ 2).choose 2 + (q ^ 2 + q) * (2 * q.choose 2) := by ring
    rw [e6, hc1]
    -- goal: q ^ 2 * (q ^ 2 - 1) + (q ^ 2 + q) * (2 * q.choose 2) = 2 * ((q-1)*(q^2*(q+1)))
    rw [e3]
    -- replace the remaining choose by its doubled form
    have e7 : (q ^ 2 + q) * (2 * q.choose 2)
        = (q ^ 2 + q) * (q * (q - 1)) := by rw [hc2]
    rw [e7]
    -- goal is exactly e5
    exact e5
  -- cancel the factor 2, then cancel (q - 1) > 0
  have h2 : 2 * ((q - 1) * R.card) ≤ 2 * ((q ^ 2).choose 2 + (q ^ 2 + q) * q.choose 2) := by omega
    -- omega: nonlinear products are atoms; this is linear in them
  rw [heq] at h2
  have h3 : (q - 1) * R.card ≤ (q - 1) * (q ^ 2 * (q + 1)) :=
    Nat.le_of_mul_le_mul_left h2 (by omega : 0 < 2)
  exact Nat.le_of_mul_le_mul_left h3 (by omega : 0 < q - 1)


open Classical

/-- Lines of the plane over `K`: sloping `y = m*x + b` and vertical `x = c`. -/
abbrev Line (K : Type*) := (K × K) ⊕ K

/-- A point lies on the line shifted by `s`. -/
def onShift {K : Type*} [Add K] [Mul K] (s : K) : Line K → K × K → Prop
  | Sum.inl (m, b), ⟨x, y⟩ => y = m * x + b + s
  | Sum.inr c, ⟨x, _⟩ => x = c + s

theorem onShift_inl {K : Type*} [Add K] [Mul K] {s m b x y : K} :
    onShift s (Sum.inl (m, b)) (x, y) ↔ y = m * x + b + s := Iff.rfl

theorem onShift_inr {K : Type*} [Add K] [Mul K] {s c x y : K} :
    onShift s (Sum.inr c) (x, y) ↔ x = c + s := Iff.rfl

/-- Each shifted line contains exactly `Fintype.card K` points. -/
theorem card_filter_onShift {K : Type*} [Field K] [Fintype K] (s : K) (ℓ : Line K) :
    (Finset.univ.filter fun p : K × K => onShift s ℓ p).card = Fintype.card K := by
  rcases ℓ with ⟨m, b⟩ | c
  · -- sloping line: one point for each x
    have hbij : Finset.univ.filter (fun p : K × K => onShift s (Sum.inl (m, b)) p) =
        Finset.image (fun x => (x, m * x + b + s)) Finset.univ := by
      apply Finset.Subset.antisymm
      · intro p hp
        obtain ⟨x, y⟩ := p
        simp only [Finset.mem_filter] at hp
        rw [onShift_inl] at hp
        refine Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩
        exact Prod.ext rfl (hp.2.symm)
      · intro p hp
        obtain ⟨x, y⟩ := p
        obtain ⟨a, ha, hxy⟩ := Finset.mem_image.mp hp
        have hx : a = x := congrArg Prod.fst hxy
        have hy : m * a + b + s = y := congrArg Prod.snd hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [onShift_inl, ← hx] at *
        exact hy.symm
    rw [hbij, Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro x₁ x₂ h
      simpa using congrArg Prod.fst h
  · -- vertical line: one point for each y
    have hbij : Finset.univ.filter (fun p : K × K => onShift s (Sum.inr c) p) =
        Finset.image (fun y => (c + s, y)) Finset.univ := by
      apply Finset.Subset.antisymm
      · intro p hp
        obtain ⟨x, y⟩ := p
        simp only [Finset.mem_filter] at hp
        rw [onShift_inr] at hp
        refine Finset.mem_image.mpr ⟨y, Finset.mem_univ _, ?_⟩
        exact Prod.ext (hp.2.symm) rfl
      · intro p hp
        obtain ⟨x, y⟩ := p
        obtain ⟨a, ha, hxy⟩ := Finset.mem_image.mp hp
        have hx : c + s = x := congrArg Prod.fst hxy
        have hy : a = y := congrArg Prod.snd hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [onShift_inr, ← hy] at *
        exact hx.symm
    rw [hbij, Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro y₁ y₂ h
      simpa using congrArg Prod.snd h

theorem lineCard (K : Type*) [Fintype K] :
    Fintype.card (Line K) = Fintype.card K * Fintype.card K + Fintype.card K := by
  simp only [Line, Fintype.card_sum, Fintype.card_prod]

/-- The packing over the field: for `s : K`, cells `(ℓ, pt)` with `pt` on the line shifted by `s`. -/
noncomputable def planePack {K : Type*} [Field K] [Fintype K] :
    K → Finset (Σ _ : Line K, K × K) := fun s =>
  Finset.univ.sigma fun ℓ : Line K => Finset.univ.filter (fun p => onShift s ℓ p)

theorem planePack_card {K : Type*} [Field K] [Fintype K] (s : K) :
    (planePack s).card = Fintype.card K * (Fintype.card K ^ 2 + Fintype.card K) := by
  simp only [planePack, Finset.card_sigma]
  have hsum' : ∀ ℓ ∈ Finset.univ,
      (Finset.univ.filter fun p : K × K => onShift s ℓ p).card = Fintype.card K := by
    intro _ _; exact card_filter_onShift s _
  rw [Finset.sum_congr rfl hsum']
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_univ, lineCard K, Nat.cast_id]
  ring

/-- Two different lines have at most one common point (after shifting by the same `s`). -/
theorem le_one_inter {K : Type*} [Field K] (s : K) (ℓ₁ ℓ₂ : Line K) (hne : ℓ₁ ≠ ℓ₂)
    (pt₁ pt₂ : K × K) (h11 : onShift s ℓ₁ pt₁) (h12 : onShift s ℓ₁ pt₂)
    (h21 : onShift s ℓ₂ pt₁) (h22 : onShift s ℓ₂ pt₂) : pt₁ = pt₂ := by
  obtain ⟨x₁, y₁⟩ := pt₁
  obtain ⟨x₂, y₂⟩ := pt₂
  rcases ℓ₁ with ⟨m₁, b₁⟩ | c₁ <;> rcases ℓ₂ with ⟨m₂, b₂⟩ | c₂
  · -- both sloping: (m₁, b₁), (m₂, b₂)
    simp only [onShift_inl] at h11 h12 h21 h22
    by_cases hm : m₁ = m₂
    · -- same slope: the common point forces equal intercepts, so the lines coincide
      exfalso
      have hb : b₁ = b₂ := by
        subst hm
        have e4 : b₁ - b₂ = 0 := by linear_combination h21 - h11
        exact sub_eq_zero.mp e4
      apply hne
      simp [hm, hb]
    · -- different slopes: solve for both x's and compare
      have hx1 : (m₁ - m₂) * x₁ = b₂ - b₁ := by linear_combination h21 - h11
      have hx2 : (m₁ - m₂) * x₂ = b₂ - b₁ := by linear_combination h22 - h12
      have hd : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
      have hxeq : x₁ = x₂ := by
        rw [eq_comm, ← mul_right_inj' hd]
        calc (m₁ - m₂) * x₂ = b₂ - b₁ := hx2
          _ = (m₁ - m₂) * x₁ := hx1.symm
      have hyeq : y₁ = y₂ := by
        rw [h11, h12, hxeq]
      exact Prod.ext hxeq hyeq
  · -- sloping ℓ₁ and vertical c₂: both points lie on the vertical line x = c₂ + s
    simp only [onShift_inl] at h11 h12
    simp only [onShift_inr] at h21 h22
    have hx : x₁ = x₂ := by rw [h21, h22]
    have hy : y₁ = y₂ := by rw [h11, h12, hx]
    exact Prod.ext hx hy
  · -- vertical c₁ and sloping ℓ₂: both points lie on the vertical line x = c₁ + s
    simp only [onShift_inr] at h11 h12
    simp only [onShift_inl] at h21 h22
    have hx : x₁ = x₂ := by rw [h11, h12]
    have hy : y₁ = y₂ := by rw [h21, h22, hx]
    exact Prod.ext hx hy
  · -- both vertical: the points lie on different vertical lines, contradiction
    simp only [onShift_inr] at h11 h12 h21 h22
    exfalso
    apply hne
    have hc : c₁ + s = c₂ + s := by rw [← h11, ← h21]
    have hc' : c₁ = c₂ := add_right_cancel hc
    exact congrArg Sum.inr hc'

/-- Membership in `planePack` is just the shifted-line condition. -/
theorem planePack_mem_iff {K : Type*} [Field K] [Fintype K] (s u : K) (ℓ : Line K) (pt : K × K) :
    (⟨ℓ, pt⟩ ∈ planePack s ↔ onShift s ℓ pt) ∧ (⟨ℓ, pt⟩ ∈ planePack u ↔ onShift u ℓ pt) := by
  constructor <;> simp only [planePack, Finset.mem_sigma, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The packing over the field: no rectangle among the cells of one shifted line set. -/
theorem planePack_no_rect {K : Type*} [Field K] [Fintype K] (s : K) :
    ∀ ⦃pt₁ pt₂ : K × K⦄, pt₁ ≠ pt₂ → ∀ ⦃ℓ₁ ℓ₂ : Line K⦄, ℓ₁ ≠ ℓ₂ →
      ¬ ((⟨ℓ₁, pt₁⟩ ∈ planePack s ∧ ⟨ℓ₁, pt₂⟩ ∈ planePack s) ∧
         (⟨ℓ₂, pt₁⟩ ∈ planePack s ∧ ⟨ℓ₂, pt₂⟩ ∈ planePack s)) := by
  intro pt₁ pt₂ hpts ℓ₁ ℓ₂ hlne hmem
  obtain ⟨h11, h12⟩ := hmem.1
  obtain ⟨h21, h22⟩ := hmem.2
  have m1 : onShift s ℓ₁ pt₁ := by simpa [planePack] using h11
  have m2 : onShift s ℓ₁ pt₂ := by simpa [planePack] using h12
  have m3 : onShift s ℓ₂ pt₁ := by simpa [planePack] using h21
  have m4 : onShift s ℓ₂ pt₂ := by simpa [planePack] using h22
  exact hpts (le_one_inter s ℓ₁ ℓ₂ hlne pt₁ pt₂ m1 m2 m3 m4)

/-- Different shifts give disjoint sets: a cell determines `s`. -/
theorem planePack_disjoint {K : Type*} [Field K] [Fintype K] (s t : K) (hst : s ≠ t) :
    Disjoint (planePack s) (planePack t) := by
  rw [Finset.disjoint_left]
  rintro ⟨ℓ, ⟨x, y⟩⟩ h1 h2
  have m1 : onShift s ℓ (x, y) := by simpa [planePack] using h1
  have m2 : onShift t ℓ (x, y) := by simpa [planePack] using h2
  rcases ℓ with ⟨m, b⟩ | c <;> simp only [onShift_inl, onShift_inr] at m1 m2
  · -- sloping line: same point and slope forces equal intercepts plus s = t
    have : s = t := by linear_combination m2 - m1
    exact absurd this hst
  · -- vertical line: x = c + s = c + t forces s = t
    have hcst : c + s = c + t := m1.symm.trans m2
    have : s = t := add_left_cancel hcst
    exact absurd this hst


theorem packing_plane {q : ℕ} (hq : IsPrimePow q) :
    Packing (q ^ 2) (q ^ 2 + q) (q ^ 2 * (q + 1)) q := by
  obtain ⟨p, k, hp, hk_pos, hpk⟩ := hq
  haveI : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let K := GaloisField p k
  haveI : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q := by
    rw [Fintype.card_eq_nat_card]
    exact (GaloisField.card p k hk_pos.ne').trans hpk
  classical
  -- bijections onto the Fin types: points ↦ rows, lines ↦ columns
  have ept : K × K ≃ Fin (q ^ 2) := by
    refine Fintype.equivFinOfCardEq ?_
    show Fintype.card (K × K) = _
    simp only [Fintype.card_prod, hcardK]; ring
  have eln : Line K ≃ Fin (q ^ 2 + q) := by
    refine Fintype.equivFinOfCardEq ?_
    show Fintype.card ((K × K) ⊕ K) = _
    simp only [Fintype.card_sum, Fintype.card_prod, hcardK]; ring
  -- index i of the packing ↔ shift s_i ∈ K
  let sv : Fin q ≃ K := (Fintype.equivFinOfCardEq hcardK).symm
  -- transport cell (ℓ, pt) ↦ (row = ept pt, col = eln ℓ)
  let fcell : (Σ _ : Line K, K × K) → Fin (q ^ 2) × Fin (q ^ 2 + q) :=
    fun cell => ⟨ept cell.2, eln cell.1⟩
  have hf_inj : Function.Injective fcell := by
    intro c₁ c₂ h
    obtain ⟨ℓ₁, pt₁⟩ := c₁
    obtain ⟨ℓ₂, pt₂⟩ := c₂
    have h' : (ept pt₁, eln ℓ₁) = (ept pt₂, eln ℓ₂) := by simpa [fcell] using h
    obtain rfl := ept.injective (congrArg Prod.fst h')
    obtain rfl := eln.injective (congrArg Prod.snd h')
    rfl
  refine ⟨fun i => (planePack (sv i)).image fcell, ?_, ?_, ?_⟩
  · -- no rectangle in any layer
    intro i hr
    obtain ⟨y₁, y₂, z₁, z₂, hy, hz, hc11, hc12, hc21, hc22⟩ := hr
    obtain ⟨⟨ℓA, ptA⟩, hmA, heqA⟩ := Finset.mem_image.1 hc11
    obtain ⟨⟨ℓB, ptB⟩, hmB, heqB⟩ := Finset.mem_image.1 hc12
    obtain ⟨⟨ℓC, ptC⟩, hmC, heqC⟩ := Finset.mem_image.1 hc21
    obtain ⟨⟨ℓD, ptD⟩, hmD, heqD⟩ := Finset.mem_image.1 hc22
    have mA : onShift (sv i) ℓA ptA := by simpa [planePack] using hmA
    have mB : onShift (sv i) ℓB ptB := by simpa [planePack] using hmB
    have mC : onShift (sv i) ℓC ptC := by simpa [planePack] using hmC
    have mD : onShift (sv i) ℓD ptD := by simpa [planePack] using hmD
    -- turn the image equations into plain pair equalities
    have eA : (ept ptA, eln ℓA) = (y₁, z₁) := by simpa [fcell] using heqA
    have eB : (ept ptB, eln ℓB) = (y₁, z₂) := by simpa [fcell] using heqB
    have eC : (ept ptC, eln ℓC) = (y₂, z₁) := by simpa [fcell] using heqC
    have eD : (ept ptD, eln ℓD) = (y₂, z₂) := by simpa [fcell] using heqD
    -- cells in the same row have equal points (ept injective) ...
    have hptAB : ptA = ptB := ept.injective ((Prod.mk.inj eA).1.trans (Prod.mk.inj eB).1.symm)
    have hptCD : ptC = ptD := ept.injective ((Prod.mk.inj eC).1.trans (Prod.mk.inj eD).1.symm)
    -- ... and cells in the same column have equal lines (eln injective)
    have hℓAC : ℓC = ℓA := eln.injective ((Prod.mk.inj eC).2.trans (Prod.mk.inj eA).2.symm)
    have hℓBD : ℓD = ℓB := eln.injective ((Prod.mk.inj eD).2.trans (Prod.mk.inj eB).2.symm)
    -- ... and the two columns differ, so the two lines differ
    have heqA1 : ept ptA = y₁ := (Prod.mk.inj eA).1
    have heqA2 : eln ℓA = z₁ := (Prod.mk.inj eA).2
    have heqB2 : eln ℓB = z₂ := (Prod.mk.inj eB).2
    have heqC1 : ept ptC = y₂ := (Prod.mk.inj eC).1
    have hℓAB : ℓA ≠ ℓB := by
      intro h
      rw [h] at heqA2
      exact hz.ne' (heqB2.symm.trans heqA2)
    -- ptA lies on both shifted lines ℓA and ℓB; likewise ptC ⇒ ptA = ptC, contradicting y₁ < y₂
    have hBA : onShift (sv i) ℓB ptA := by rw [← hptAB] at mB; exact mB
    have hCA : onShift (sv i) ℓA ptC := by rw [hℓAC] at mC; exact mC
    have hCB : onShift (sv i) ℓB ptC := by rw [hℓBD, ← hptCD] at mD; exact mD
    have hLE : ptA = ptC := le_one_inter (sv i) ℓA ℓB hℓAB ptA ptC mA hCA hBA hCB
    exact hy.ne (heqA1.symm.trans ((congrArg ept hLE).trans heqC1))
  · -- every layer has the right number of cells
    intro i
    rw [Finset.card_image_of_injective _ hf_inj, planePack_card]
    simp only [hcardK]; ring
  · -- different shifts give disjoint sets
    intro i j hij
    rw [Finset.disjoint_left]
    rintro ⟨y, z⟩ hy hz
    obtain ⟨⟨ℓ₁, pt₁⟩, hm1, heq1⟩ := Finset.mem_image.1 hy
    obtain ⟨⟨ℓ₂, pt₂⟩, hm2, heq2⟩ := Finset.mem_image.1 hz
    have m1 : onShift (sv i) ℓ₁ pt₁ := by simpa [planePack] using hm1
    have m2 : onShift (sv j) ℓ₂ pt₂ := by simpa [planePack] using hm2
    have e1 : (ept pt₁, eln ℓ₁) = (y, z) := by simpa [fcell] using heq1
    have e2 : (ept pt₂, eln ℓ₂) = (y, z) := by simpa [fcell] using heq2
    have hpt : pt₁ = pt₂ := ept.injective ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
    have hℓ : ℓ₁ = ℓ₂ := eln.injective ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)
    have hsv : sv i ≠ sv j := fun heq => hij (sv.injective heq)
    subst hpt; subst hℓ
    exact Finset.disjoint_left.mp (planePack_disjoint (sv i) (sv j) hsv) hm1 hm2



/-- Helper: a prime power is at least 2. -/
theorem two_le_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) : 2 ≤ q := by
  obtain ⟨p, k, hp, hk_pos, hpk⟩ := hq
  have hp2 : Nat.Prime p := Nat.prime_iff.mpr hp
  have h : 2 ≤ p ^ k := calc
    2 ≤ p := Nat.Prime.two_le hp2
    _ = p ^ 1 := by rw [Nat.pow_one]
    _ ≤ p ^ k := Nat.pow_le_pow_right (Nat.le_of_lt hp2.one_lt) (by omega : 1 ≤ k)
  rwa [hpk] at h

/-- Helper: shrink a packing to fewer sets. -/
theorem packing_subset {b c z n m : ℕ} (hmn : m ≤ n) (P : Packing b c z n) :
    Packing b c z m := by
  obtain ⟨R, hRnr, hRcard, hRdisj⟩ := P
  let e : Fin m → Fin n := fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩
  refine ⟨fun i => R (e i), ?_, ?_, ?_⟩
  · intro i; exact hRnr _
  · intro i; exact hRcard _
  · intro i j hij
    refine hRdisj _ _ ?_
    intro heq
    exact hij (Fin.ext (by simpa [e] using congrArg Fin.val heq))

theorem thin_formula {a q : ℕ} (ha : 1 ≤ a) (hq : IsPrimePow q) (h : a.choose 2 ≤ q) :
    IsGreatest (Sizes3 a (q ^ 2) (q ^ 2 + q))
      (q ^ 2 * (q ^ 2 + q) + a.choose 2 * (q ^ 2 * (q + 1))) := by
  have hz : ∀ R : Finset (Fin (q ^ 2) × Fin (q ^ 2 + q)), ¬ HasRect R →
      R.card ≤ q ^ 2 * (q + 1) := fun R hR => z_plane (two_le_of_isPrimePow hq) R hR
  have hP : Packing (q ^ 2) (q ^ 2 + q) (q ^ 2 * (q + 1)) (a.choose 2) :=
    packing_subset h (packing_plane hq)
  exact (exact_iff_packing ha hz).2 hP

end TallBox.Thin
