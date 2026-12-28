import TallBox.Mid

/-! Pair counting for thin blocks. Statements by Claude, proofs by Clyde.
The basic inequality is due to Mulrenin and Nagle (2024). -/

open Finset

namespace TallBox.Thin

/-- Four corners of a rectangle are filled. -/
def HasRect {b c : ℕ} (R : Finset (Fin b × Fin c)) : Prop :=
  ∃ y₁ y₂ z₁ z₂, y₁ < y₂ ∧ z₁ < z₂ ∧
    (y₁, z₁) ∈ R ∧ (y₁, z₂) ∈ R ∧ (y₂, z₁) ∈ R ∧ (y₂, z₂) ∈ R

/-- The layers that contain the position `p`. -/
def col {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (p : Fin b × Fin c) : Finset (Fin a) :=
  univ.filter fun x => (x, p) ∈ S

/-- The positions that are filled in both layers. -/
def common {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (x₁ x₂ : Fin a) :
    Finset (Fin b × Fin c) :=
  univ.filter fun p => (x₁, p) ∈ S ∧ (x₂, p) ∈ S

theorem card_eq_sum_col {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) :
    S.card = ∑ p, (col S p).card := by
  have h1 : ∀ q : Fin a × Fin b × Fin c, ((if q ∈ S then 1 else 0) : ℕ) = if q ∈ S then 1 else 0 := fun _ => rfl
  calc S.card = (univ.filter fun q : Fin a × Fin b × Fin c => q ∈ S).card := by simp
    _ = ∑ q : Fin a × Fin b × Fin c, (if q ∈ S then (1 : ℕ) else 0) := by rw [Finset.card_filter]
    _ = ∑ x : Fin a, ∑ p : Fin b × Fin c, if (x, p) ∈ S then (1 : ℕ) else 0 := Fintype.sum_prod_type _
    _ = ∑ p : Fin b × Fin c, ∑ x : Fin a, if (x, p) ∈ S then (1 : ℕ) else 0 := by rw [sum_comm]
    _ = ∑ p, (col S p).card := by
      apply sum_congr rfl; intro p _
      show ∑ x : Fin a, (if (x, p) ∈ S then (1 : ℕ) else 0) = (univ.filter fun x => (x, p) ∈ S).card
      rw [Finset.card_filter]

theorem common_no_rect {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S)
    (x₁ x₂ : Fin a) (hx : x₁ < x₂) : ¬ HasRect (common S x₁ x₂) := by
  intro ⟨y₁, y₂, z₁, z₂, hy12, hz12, hm11, hm12, hm21, hm22⟩
  simp only [common, Finset.mem_filter, Finset.mem_univ, true_and] at hm11 hm12 hm21 hm22
  exact hS ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx, hy12, hz12, hm11.1, hm12.1, hm21.1, hm22.1, hm11.2,
    hm12.2, hm21.2, hm22.2⟩

theorem pair_count {a b c z : ℕ}
    (hz : ∀ R : Finset (Fin b × Fin c), ¬ HasRect R → R.card ≤ z)
    (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S) :
    ∑ p, (col S p).card.choose 2 ≤ a.choose 2 * z := by
  classical
  set A : Finset (Finset (Fin a)) := powersetCard 2 univ with hAdef
  have key : ∀ p : Fin b × Fin c,
      powersetCard 2 (col S p) = A.filter fun P => P ⊆ col S p := by
    intro p
    ext P
    rw [Finset.mem_powersetCard]
    constructor
    · intro h
      obtain ⟨hsub, hcard⟩ := h
      apply Finset.mem_filter.2
      exact ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩, hsub⟩
    · intro h
      obtain ⟨hPA, hsub⟩ := Finset.mem_filter.1 h
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.1 hPA
      exact ⟨hsub, hcard⟩
  have hterm : ∀ p : Fin b × Fin c, (col S p).card.choose 2 =
      ((A.filter fun P => P ⊆ col S p)).card := by
    intro p
    rw [← Finset.card_powersetCard, key]
  -- swap the sums
  have hswap : ∑ p : Fin b × Fin c, ((A.filter fun P => P ⊆ col S p)).card =
      ∑ P ∈ A, (univ.filter fun p : Fin b × Fin c => P ⊆ col S p).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hleP : ∀ P ∈ A, (univ.filter fun p : Fin b × Fin c => P ⊆ col S p).card ≤ z := by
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
    · have hcomm : common S x₁ x₂ = common S x₂ x₁ := by
        ext p
        simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_comm
      rw [hcomm] at hcard
      have := hz _ (common_no_rect S hS x₂ x₁ hlt)
      omega
  calc ∑ p, (col S p).card.choose 2
      = ∑ p : Fin b × Fin c, ((A.filter fun P => P ⊆ col S p)).card := by
        apply sum_congr rfl; intro p _; exact hterm p
    _ = ∑ P ∈ A, (univ.filter fun p : Fin b × Fin c => P ⊆ col S p).card := hswap
    _ ≤ ∑ P ∈ A, z := Finset.sum_le_sum hleP
    _ = (A.card : ℕ) * z := by rw [Finset.sum_const]; simp
    _ = a.choose 2 * z := by rw [hAdef, Finset.card_powersetCard]; simp

theorem card_le_pairs {a b c z : ℕ}
    (hz : ∀ R : Finset (Fin b × Fin c), ¬ HasRect R → R.card ≤ z)
    (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S) :
    S.card ≤ b * c + a.choose 2 * z := by
  have key : ∀ t : ℕ, t ≤ t.choose 2 + 1 := by
    intro t
    rcases t with _ | _ | _ | k
    · decide
    · decide
    · decide
    · show k + 3 ≤ (k + 3).choose 2 + 1
      have h : Nat.choose (k + 3) 2 = Nat.choose (k + 2) 1 + Nat.choose (k + 2) 2 :=
        Nat.choose_succ_succ (n := k + 2) (k := 1)
      rw [h, Nat.choose_one_right]
      omega
  calc S.card = ∑ p : Fin b × Fin c, (col S p).card := card_eq_sum_col S
    _ ≤ ∑ p : Fin b × Fin c, ((col S p).card.choose 2 + 1) := by
        apply sum_le_sum; intro p _; exact key _
    _ = (∑ p : Fin b × Fin c, (col S p).card.choose 2) + b * c := by
        rw [sum_add_distrib]; simp
    _ ≤ a.choose 2 * z + b * c := by
        have h := pair_count hz S hS
        omega
    _ = b * c + a.choose 2 * z := by ring

-- Helper: a row-pair lies in at most one column of a rectangle-free set.
theorem pair_le_one_col {b c : ℕ} (R : Finset (Fin b × Fin c)) (hR : ¬ HasRect R)
    (P : Finset (Fin b)) (hP2 : P.card = 2) (k₁ k₂ : Fin c)
    (h₁ : ∀ y ∈ P, (y, k₁) ∈ R) (h₂ : ∀ y ∈ P, (y, k₂) ∈ R) : k₁ = k₂ := by
  by_contra hne
  obtain ⟨y₁, y₂, hy12, hP⟩ := Finset.card_eq_two.1 hP2
  subst hP
  have a1 : (y₁, k₁) ∈ R := h₁ y₁ (by simp)
  have a2 : (y₂, k₁) ∈ R := h₁ y₂ (by simp)
  have b1 : (y₁, k₂) ∈ R := h₂ y₁ (by simp)
  have b2 : (y₂, k₂) ∈ R := h₂ y₂ (by simp)
  have hy : y₁ < y₂ ∨ y₂ < y₁ := by
    rcases Nat.lt_trichotomy y₁ y₂ with h | h | h
    · exact Or.inl h
    · exact absurd h (fun hv => hy12 (Fin.ext hv))
    · exact Or.inr h
  have hk : k₁ < k₂ ∨ k₂ < k₁ := by
    rcases Nat.lt_trichotomy k₁ k₂ with h | h | h
    · exact Or.inl h
    · exact absurd h (fun hv => hne (Fin.ext hv))
    · exact Or.inr h
  rcases hy with hy | hy <;> rcases hk with hk | hk
  · exact hR ⟨y₁, y₂, k₁, k₂, hy, hk, a1, b1, a2, b2⟩
  · exact hR ⟨y₁, y₂, k₂, k₁, hy, hk, b1, a1, b2, a2⟩
  · exact hR ⟨y₂, y₁, k₁, k₂, hy, hk, a2, b2, a1, b1⟩
  · exact hR ⟨y₂, y₁, k₂, k₁, hy, hk, b2, a2, b1, a1⟩

theorem rect_pairs {b c : ℕ} (R : Finset (Fin b × Fin c)) (hR : ¬ HasRect R) :
    ∑ k : Fin c, (univ.filter fun y : Fin b => (y, k) ∈ R).card.choose 2 ≤ b.choose 2 := by
  classical
  set A : Finset (Finset (Fin b)) := powersetCard 2 univ with hAdef
  have key : ∀ k : Fin c, powersetCard 2 (univ.filter fun y : Fin b => (y, k) ∈ R) =
      A.filter fun P => P ⊆ univ.filter fun y => (y, k) ∈ R := by
    intro k
    ext P
    rw [Finset.mem_powersetCard]
    constructor
    · intro h
      obtain ⟨hsub, hcard⟩ := h
      apply Finset.mem_filter.2
      exact ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩, hsub⟩
    · intro h
      obtain ⟨hPA, hsub⟩ := Finset.mem_filter.1 h
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.1 hPA
      exact ⟨hsub, hcard⟩
  have hterm : ∀ k : Fin c, (univ.filter fun y : Fin b => (y, k) ∈ R).card.choose 2 =
      ((A.filter fun P => P ⊆ univ.filter fun y => (y, k) ∈ R)).card := by
    intro k
    rw [← Finset.card_powersetCard, key]
  have hswap : ∑ k : Fin c, ((A.filter fun P => P ⊆ univ.filter fun y => (y, k) ∈ R)).card =
      ∑ P ∈ A, (univ.filter fun k : Fin c => P ⊆ univ.filter fun y => (y, k) ∈ R).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hle : ∀ P ∈ A, (univ.filter fun k : Fin c => P ⊆ univ.filter fun y => (y, k) ∈ R).card ≤ 1 := by
    intro P hP
    have hPA : P ∈ powersetCard 2 univ := hP
    rw [Finset.mem_powersetCard] at hPA
    obtain ⟨_, hP2⟩ := hPA
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    by_contra hne
    have h1 : ∀ y ∈ P, (y, k₁) ∈ R := by
      intro y hy
      simpa using (Finset.mem_filter.1 hk₁).2 hy
    have h2 : ∀ y ∈ P, (y, k₂) ∈ R := by
      intro y hy
      simpa using (Finset.mem_filter.1 hk₂).2 hy
    exact hne (pair_le_one_col R hR P hP2 k₁ k₂ h1 h2)
  calc ∑ k : Fin c, (univ.filter fun y : Fin b => (y, k) ∈ R).card.choose 2
      = ∑ k : Fin c, ((A.filter fun P => P ⊆ univ.filter fun y => (y, k) ∈ R)).card := by
        apply sum_congr rfl; intro k _; exact hterm k
    _ = ∑ P ∈ A, (univ.filter fun k : Fin c => P ⊆ univ.filter fun y => (y, k) ∈ R).card := hswap
    _ ≤ ∑ P ∈ A, 1 := sum_le_sum hle
    _ = A.card := by simp
    _ = b.choose 2 := by rw [hAdef, Finset.card_powersetCard]; simp

theorem two_mul_le_choose (t : ℕ) : 2 * t ≤ t.choose 2 + 3 := by
  rcases Nat.lt_or_ge t 7 with h | h
  · interval_cases t <;> decide
  · have h4 : t.choose 2 = t * (t - 1) / 2 := Nat.choose_two_right t
    have h8 : 7 * (t - 1) ≤ t * (t - 1) := Nat.mul_le_mul_right (t - 1) (by omega : 7 ≤ t)
    have h9 : 7 * (t - 1) = 7 * t - 7 := by rw [Nat.mul_sub_left_distrib, mul_one]
    have h6 : t * (t - 1) ≥ 2 * t + 6 := by omega
    have h7 : t * (t - 1) / 2 ≥ t + 3 :=
      Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by omega)
    omega

theorem z_5_7 (R : Finset (Fin 5 × Fin 7)) (hR : ¬ HasRect R) : R.card ≤ 15 := by
  have hsum : R.card = ∑ k : Fin 7, (univ.filter fun y : Fin 5 => (y, k) ∈ R).card := by
    calc R.card = ((univ : Finset (Fin 5 × Fin 7)).filter fun q => q ∈ R).card := by simp
      _ = ∑ q : Fin 5 × Fin 7, if q ∈ R then (1 : ℕ) else 0 := by rw [Finset.card_filter]
      _ = ∑ y : Fin 5, ∑ k : Fin 7, if (y, k) ∈ R then (1 : ℕ) else 0 := Fintype.sum_prod_type _
      _ = ∑ k : Fin 7, ∑ y : Fin 5, if (y, k) ∈ R then (1 : ℕ) else 0 := by rw [Finset.sum_comm]
      _ = ∑ k : Fin 7, (univ.filter fun y => (y, k) ∈ R).card := by
        apply sum_congr rfl; intro k _
        rw [Finset.card_filter]
  have hrp : ∑ k : Fin 7, (univ.filter fun y : Fin 5 => (y, k) ∈ R).card.choose 2 ≤ 10 := by
    have h := rect_pairs R hR
    have hc : Nat.choose 5 2 = 10 := by decide
    rw [hc] at h
    exact h
  have hsumle : 2 * ∑ k : Fin 7, (univ.filter fun y : Fin 5 => (y, k) ∈ R).card ≤
      ∑ k : Fin 7, ((univ.filter fun y : Fin 5 => (y, k) ∈ R).card.choose 2 + 3) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro k _
    exact two_mul_le_choose _
  have hsplit : ∑ k : Fin 7, ((univ.filter fun y : Fin 5 => (y, k) ∈ R).card.choose 2 + 3) =
      (∑ k : Fin 7, (univ.filter fun y : Fin 5 => (y, k) ∈ R).card.choose 2) + 21 := by
    rw [sum_add_distrib]; simp
  omega

theorem lim_4_5_7 (S : Finset (Fin 4 × Fin 5 × Fin 7)) (hS : ¬ HasBox3 S) : S.card ≤ 97 := by
  have hsum : S.card = ∑ p : Fin 5 × Fin 7, (col S p).card := card_eq_sum_col S
  have hrp : ∑ p : Fin 5 × Fin 7, (col S p).card.choose 2 ≤ 90 := by
    have h := pair_count (z := 15) (fun R hR => z_5_7 R hR) S hS
    have hc : Nat.choose 4 2 = 6 := by decide
    rw [hc] at h
    omega
  have hsumle : 2 * ∑ p : Fin 5 × Fin 7, (col S p).card ≤
      ∑ p : Fin 5 × Fin 7, ((col S p).card.choose 2 + 3) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro p _
    exact two_mul_le_choose _
  have hsplit : ∑ p : Fin 5 × Fin 7, ((col S p).card.choose 2 + 3) =
      (∑ p : Fin 5 × Fin 7, (col S p).card.choose 2) + 105 := by
    rw [sum_add_distrib]; simp
  omega

/-- A 4 × 5 × 7 block with 97 cells; the encoding is the one of `goodList`. -/
def exThin : List ℕ := [260981, 630718, 480987, 1011373, 957915, 997223, 716030]

theorem checkThin : exThin.length = 7 ∧ TallBox.Bases.goodList 4 5 exThin = true ∧
    (exThin.map (TallBox.Bases.cells 4 5)).sum = 97 := by
  set_option maxRecDepth 1000000 in decide +kernel

theorem sizes3_4_5_7 : IsGreatest (Sizes3 4 5 7) 97 := by
  obtain ⟨h1, h2, h3⟩ := checkThin
  refine ⟨by rw [← h3]; exact TallBox.Mid.helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_4_5_7 S hS

end TallBox.Thin
