import TallBox.Mid6First
import TallBox.Mid6Perm

/-! Steps for the 4 × 5 × 5 block. Statements by Claude, proofs by Clyde. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- Column `y` of a layer, as a number. -/
def cm (A : Finset (Fin 5 × Fin 4)) (y : Fin 4) : ℕ := maskOf (col A y)

/-- Code, number of rectangles and size of a layer, as in the finite check. -/
def info (A : Finset (Fin 5 × Fin 4)) : ℕ × ℕ × ℕ :=
  (lcode (cm A 0) (cm A 1) (cm A 2) (cm A 3), lcount (cm A 0) (cm A 1) (cm A 2) (cm A 3),
    lsize (cm A 0) (cm A 1) (cm A 2) (cm A 3))

/-- 14a -/
theorem info_size (A : Finset (Fin 5 × Fin 4)) : (info A).2.2 = A.card := by
  have h0 : pc (maskOf (col A 0)) = (col A 0).card := (mask_facts _).2.1
  have h1 : pc (maskOf (col A 1)) = (col A 1).card := (mask_facts _).2.1
  have h2 : pc (maskOf (col A 2)) = (col A 2).card := (mask_facts _).2.1
  have h3 : pc (maskOf (col A 3)) = (col A 3).card := (mask_facts _).2.1
  simp only [info, lsize, cm, h0, h1, h2, h3]
  exact (Fin.sum_univ_four (fun i => (col A i).card)).symm.trans (card_eq_sum_col A).symm

/-- 14b1 -/
theorem sum_pairs_four (f : Finset (Fin 4) → ℕ) : ∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), f P =
    f {0, 1} + f {0, 2} + f {1, 2} + f {0, 3} + f {1, 3} + f {2, 3} := by
  have hp : powersetCard 2 (univ : Finset (Fin 4)) =
      ({ {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3} } : Finset (Finset (Fin 4))) := by
    decide
  rw [hp]
  classical
  have h1 : ({ {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3} } : Finset (Finset (Fin 4))) =
      insert {0, 1} ({ {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3} } : Finset (Finset (Fin 4))) := by decide
  have h2 : ({ {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3} } : Finset (Finset (Fin 4))) =
      insert {0, 2} ({ {1, 2}, {0, 3}, {1, 3}, {2, 3} } : Finset (Finset (Fin 4))) := by decide
  have h3 : ({ {1, 2}, {0, 3}, {1, 3}, {2, 3} } : Finset (Finset (Fin 4))) =
      insert {1, 2} ({ {0, 3}, {1, 3}, {2, 3} } : Finset (Finset (Fin 4))) := by decide
  have h4 : ({ {0, 3}, {1, 3}, {2, 3} } : Finset (Finset (Fin 4))) =
      insert {0, 3} ({ {1, 3}, {2, 3} } : Finset (Finset (Fin 4))) := by decide
  have h5 : ({ {1, 3}, {2, 3} } : Finset (Finset (Fin 4))) =
      insert {1, 3} ({ {2, 3} } : Finset (Finset (Fin 4))) := by decide
  rw [h1, Finset.sum_insert (by decide), h2, Finset.sum_insert (by decide),
    h3, Finset.sum_insert (by decide), h4, Finset.sum_insert (by decide),
    h5, Finset.sum_insert (by decide)]
  ac_rfl

/-- 14b2: rectangles counted by their pair of columns. -/
theorem card_rects_eq_sum_cols {a b : ℕ} (A : Finset (Fin a × Fin b)) : (rects A).card =
    ∑ Q ∈ powersetCard 2 (univ : Finset (Fin b)),
      (univ.filter fun x : Fin a => ∀ y ∈ Q, (x, y) ∈ A).card.choose 2 := by
  classical
  -- Rewrite the filter over the product with an explicit membership condition.
  have h1 : rects A = ((powersetCard 2 (univ : Finset (Fin a))) ×ˢ
      powersetCard 2 (univ : Finset (Fin b))).filter
        fun R => ∀ y ∈ R.2, ∀ x ∈ R.1, (x, y) ∈ A := by
    ext ⟨P, Q⟩
    simp only [rects, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hPu, hPc⟩, ⟨hQu, hQc⟩⟩, hR⟩
      refine ⟨⟨⟨hPu, hPc⟩, ⟨hQu, hQc⟩⟩, ?_⟩
      intro y hy x hx
      exact hR (Finset.mem_product.mpr ⟨hx, hy⟩)
    · rintro ⟨⟨⟨hPu, hPc⟩, ⟨hQu, hQc⟩⟩, hsub⟩
      refine ⟨⟨⟨hPu, hPc⟩, ⟨hQu, hQc⟩⟩, ?_⟩
      intro p hp
      have hp' := Finset.mem_product.mp hp
      exact hsub p.2 hp'.2 p.1 hp'.1
  rw [h1]
  -- Write the card of a filter as a double sum over the product, Q outside.
  have h2 : (((powersetCard 2 (univ : Finset (Fin a))) ×ˢ
      powersetCard 2 (univ : Finset (Fin b))).filter
        fun R => ∀ y ∈ R.2, ∀ x ∈ R.1, (x, y) ∈ A).card =
      ∑ Q ∈ powersetCard 2 (univ : Finset (Fin b)),
        ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
          if ∀ y ∈ Q, ∀ x ∈ P, (x, y) ∈ A then 1 else 0 := by
    rw [Finset.card_filter]
    have hsplit : (∑ R ∈ powersetCard 2 (univ : Finset (Fin a)) ×ˢ
        powersetCard 2 (univ : Finset (Fin b)),
          if ∀ y ∈ R.2, ∀ x ∈ R.1, (x, y) ∈ A then 1 else 0) =
        ∑ Q ∈ powersetCard 2 (univ : Finset (Fin b)),
          ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
            if ∀ y ∈ Q, ∀ x ∈ P, (x, y) ∈ A then 1 else 0 := by
      have hcur : (∑ R ∈ powersetCard 2 (univ : Finset (Fin a)) ×ˢ
          powersetCard 2 (univ : Finset (Fin b)),
            if ∀ y ∈ R.2, ∀ x ∈ R.1, (x, y) ∈ A then 1 else 0) =
        ∑ R ∈ powersetCard 2 (univ : Finset (Fin a)) ×ˢ
          powersetCard 2 (univ : Finset (Fin b)),
            (fun Q P => if ∀ y ∈ Q, ∀ x ∈ P, (x, y) ∈ A then 1 else 0) R.2 R.1 := by
        refine Finset.sum_congr rfl fun R _ => ?_
        rfl
      rw [hcur, Finset.sum_product, Finset.sum_comm]
    rw [hsplit]
  rw [h2]
  -- For fixed Q, the row pairs that count are those in `powersetCard 2` of the filtered rows.
  refine Finset.sum_congr rfl fun Q _ => ?_
  have h3 : ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
      (if ∀ y ∈ Q, ∀ x ∈ P, (x, y) ∈ A then 1 else 0) =
      ((powersetCard 2 (univ : Finset (Fin a))).filter
        fun P => ∀ y ∈ Q, ∀ x ∈ P, (x, y) ∈ A).card := by
    rw [Finset.card_filter]
  rw [h3]
  have h4 : ((powersetCard 2 (univ : Finset (Fin a))).filter
      fun P => ∀ y ∈ Q, ∀ x ∈ P, (x, y) ∈ A) =
      powersetCard 2 (univ.filter fun x : Fin a => ∀ y ∈ Q, (x, y) ∈ A) := by
    ext P
    constructor
    · intro hP
      obtain ⟨hPs, hPf⟩ := Finset.mem_filter.mp hP
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hPs
      refine Finset.mem_powersetCard.mpr ⟨?_, hcard⟩
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun y hy => hPf y hy x hx⟩
    · intro hP
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨fun x hx => (Finset.mem_filter.mp (hsub hx)).1, hcard⟩
      · intro y hy x hx
        exact ((Finset.mem_filter.mp (hsub hx)).2 : ∀ z ∈ Q, (x, z) ∈ A) y hy
  rw [h4]
  exact Finset.card_powersetCard 2 _

/-- 14b3 -/
theorem common_pair (A : Finset (Fin 5 × Fin 4)) (y y' : Fin 4) :
    (univ.filter fun x : Fin 5 => ∀ z ∈ ({y, y'} : Finset (Fin 4)), (x, z) ∈ A) = col A y ∩ col A y' := by
  ext x
  simp [mem_col]

/-- 14b -/
theorem info_count (A : Finset (Fin 5 × Fin 4)) : (info A).2.1 = (rects A).card := by
  have hcp01 := common_pair A 0 1
  have hcp02 := common_pair A 0 2
  have hcp12 := common_pair A 1 2
  have hcp03 := common_pair A 0 3
  have hcp13 := common_pair A 1 3
  have hcp23 := common_pair A 2 3
  -- each tr term equals the choose-2 of a filtered pair-card
  have ht : ∀ T : Finset (Fin 5), tr (maskOf T) = T.card.choose 2 := fun T => (mask_facts T).2.2
  have h1 : tr (cm A 0 &&& cm A 1) = (univ.filter fun x : Fin 5 => ∀ z ∈ ({(0 : Fin 4), 1} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 := by
    rw [show cm A 0 &&& cm A 1 = maskOf (col A 0 ∩ col A 1) from mask_inter _ _, ← hcp01, ht]
  have h2 : tr (cm A 0 &&& cm A 2) = (univ.filter fun x : Fin 5 => ∀ z ∈ ({(0 : Fin 4), 2} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 := by
    rw [show cm A 0 &&& cm A 2 = maskOf (col A 0 ∩ col A 2) from mask_inter _ _, ← hcp02, ht]
  have h3 : tr (cm A 1 &&& cm A 2) = (univ.filter fun x : Fin 5 => ∀ z ∈ ({(1 : Fin 4), 2} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 := by
    rw [show cm A 1 &&& cm A 2 = maskOf (col A 1 ∩ col A 2) from mask_inter _ _, ← hcp12, ht]
  have h4 : tr (cm A 0 &&& cm A 3) = (univ.filter fun x : Fin 5 => ∀ z ∈ ({(0 : Fin 4), 3} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 := by
    rw [show cm A 0 &&& cm A 3 = maskOf (col A 0 ∩ col A 3) from mask_inter _ _, ← hcp03, ht]
  have h5 : tr (cm A 1 &&& cm A 3) = (univ.filter fun x : Fin 5 => ∀ z ∈ ({(1 : Fin 4), 3} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 := by
    rw [show cm A 1 &&& cm A 3 = maskOf (col A 1 ∩ col A 3) from mask_inter _ _, ← hcp13, ht]
  have h6 : tr (cm A 2 &&& cm A 3) = (univ.filter fun x : Fin 5 => ∀ z ∈ ({(2 : Fin 4), 3} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 := by
    rw [show cm A 2 &&& cm A 3 = maskOf (col A 2 ∩ col A 3) from mask_inter _ _, ← hcp23, ht]
  -- the six filtered pair-cards are the powersetCard pairs of Fin 4
  have hp01 : ({(0 : Fin 4), 1} : Finset (Fin 4)) ∈ powersetCard 2 (univ : Finset (Fin 4)) := by decide
  have hp02 : ({(0 : Fin 4), 2} : Finset (Fin 4)) ∈ powersetCard 2 (univ : Finset (Fin 4)) := by decide
  have hp12 : ({(1 : Fin 4), 2} : Finset (Fin 4)) ∈ powersetCard 2 (univ : Finset (Fin 4)) := by decide
  have hp03 : ({(0 : Fin 4), 3} : Finset (Fin 4)) ∈ powersetCard 2 (univ : Finset (Fin 4)) := by decide
  have hp13 : ({(1 : Fin 4), 3} : Finset (Fin 4)) ∈ powersetCard 2 (univ : Finset (Fin 4)) := by decide
  have hp23 : ({(2 : Fin 4), 3} : Finset (Fin 4)) ∈ powersetCard 2 (univ : Finset (Fin 4)) := by decide
  -- rewrite the sum over pairs into six explicit terms
  have hsum : ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 4)),
      (univ.filter fun x : Fin 5 => ∀ z ∈ Q, (x, z) ∈ A).card.choose 2 =
       (univ.filter fun x : Fin 5 => ∀ z ∈ ({(0 : Fin 4), 1} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 +
       (univ.filter fun x : Fin 5 => ∀ z ∈ ({(0 : Fin 4), 2} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 +
       (univ.filter fun x : Fin 5 => ∀ z ∈ ({(1 : Fin 4), 2} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 +
       (univ.filter fun x : Fin 5 => ∀ z ∈ ({(0 : Fin 4), 3} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 +
       (univ.filter fun x : Fin 5 => ∀ z ∈ ({(1 : Fin 4), 3} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 +
       (univ.filter fun x : Fin 5 => ∀ z ∈ ({(2 : Fin 4), 3} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 := by
    have hq1 : powersetCard 2 (univ : Finset (Fin 4)) =
        insert ({(0 : Fin 4), 1} : Finset (Fin 4))
          ({ {(0 : Fin 4), 2}, {(1 : Fin 4), 2}, {(0 : Fin 4), 3}, {(1 : Fin 4), 3}, {(2 : Fin 4), 3} } : Finset (Finset (Fin 4))) := by decide
    rw [hq1]
    classical
    have hn1 : ({(0 : Fin 4), 1} : Finset (Fin 4)) ∉
        ({ {(0 : Fin 4), 2}, {(1 : Fin 4), 2}, {(0 : Fin 4), 3}, {(1 : Fin 4), 3}, {(2 : Fin 4), 3} } : Finset (Finset (Fin 4))) := by decide
    have hn2 : ({(0 : Fin 4), 2} : Finset (Fin 4)) ∉
        ({ {(1 : Fin 4), 2}, {(0 : Fin 4), 3}, {(1 : Fin 4), 3}, {(2 : Fin 4), 3} } : Finset (Finset (Fin 4))) := by decide
    have hn3 : ({(1 : Fin 4), 2} : Finset (Fin 4)) ∉
        ({ {(0 : Fin 4), 3}, {(1 : Fin 4), 3}, {(2 : Fin 4), 3} } : Finset (Finset (Fin 4))) := by decide
    have hn4 : ({(0 : Fin 4), 3} : Finset (Fin 4)) ∉
        ({ {(1 : Fin 4), 3}, {(2 : Fin 4), 3} } : Finset (Finset (Fin 4))) := by decide
    have hn5 : ({(1 : Fin 4), 3} : Finset (Fin 4)) ∉
        ({ {(2 : Fin 4), 3} } : Finset (Finset (Fin 4))) := by decide
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_insert hn4, Finset.sum_insert hn5]
    ac_rfl
  -- assemble: lcount = six terms = sum over pairs = rects card
  calc (info A).2.1
      = tr (cm A 0 &&& cm A 1) + tr (cm A 0 &&& cm A 2) + tr (cm A 1 &&& cm A 2) +
          tr (cm A 0 &&& cm A 3) + tr (cm A 1 &&& cm A 3) + tr (cm A 2 &&& cm A 3) := by
        rfl
    _ = (univ.filter fun x : Fin 5 => ∀ z ∈ ({(0 : Fin 4), 1} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 +
         (univ.filter fun x : Fin 5 => ∀ z ∈ ({(0 : Fin 4), 2} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 +
         (univ.filter fun x : Fin 5 => ∀ z ∈ ({(1 : Fin 4), 2} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 +
         (univ.filter fun x : Fin 5 => ∀ z ∈ ({(0 : Fin 4), 3} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 +
         (univ.filter fun x : Fin 5 => ∀ z ∈ ({(1 : Fin 4), 3} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 +
         (univ.filter fun x : Fin 5 => ∀ z ∈ ({(2 : Fin 4), 3} : Finset (Fin 4)), (x, z) ∈ A).card.choose 2 := by
        rw [h1, h2, h3, h4, h5, h6]
    _ = ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 4)),
          (univ.filter fun x : Fin 5 => ∀ z ∈ Q, (x, z) ∈ A).card.choose 2 := hsum.symm
    _ = (rects A).card := by rw [card_rects_eq_sum_cols]

/-- 14c1: two layers without a common rectangle share at most one row in two columns. -/
theorem common_le_one (A B : Finset (Fin 5 × Fin 4)) (h : Disjoint (rects A) (rects B)) (y y' : Fin 4)
    (hy : y ≠ y') : ((col A y ∩ col A y') ∩ (col B y ∩ col B y')).card ≤ 1 := by
  classical
  by_contra hne
  have h2 : 1 < ((col A y ∩ col A y') ∩ (col B y ∩ col B y')).card := Nat.not_le.mp hne
  obtain ⟨x, hx, x', hx', hxx'⟩ := Finset.one_lt_card.mp h2
  -- unpack memberships: x and x' lie in all four columns
  have hxy : (x, y) ∈ A := mem_col.1 ((Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1)
  have hxy' : (x, y') ∈ A := mem_col.1 ((Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2)
  have hx'y : (x', y) ∈ A := mem_col.1 ((Finset.mem_inter.mp (Finset.mem_inter.mp hx').1).1)
  have hx'y' : (x', y') ∈ A := mem_col.1 ((Finset.mem_inter.mp (Finset.mem_inter.mp hx').1).2)
  have hxyB : (x, y) ∈ B := mem_col.1 ((Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1)
  have hxy'B : (x, y') ∈ B := mem_col.1 ((Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2)
  have hx'yB : (x', y) ∈ B := mem_col.1 ((Finset.mem_inter.mp (Finset.mem_inter.mp hx').2).1)
  have hx'y'B : (x', y') ∈ B := mem_col.1 ((Finset.mem_inter.mp (Finset.mem_inter.mp hx').2).2)
  -- the rectangle ({x, x'}, {y, y'}) lies in both A and B
  have hmemA : ({x, x'} : Finset (Fin 5)) ∈ powersetCard 2 univ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxx'⟩
  have hmemB : ({y, y'} : Finset (Fin 4)) ∈ powersetCard 2 univ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hy⟩
  have hRA : (({x, x'} : Finset (Fin 5)), ({y, y'} : Finset (Fin 4))) ∈ rects A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmemA, hmemB⟩, ?_⟩
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;>
      first | exact hxy | exact hxy' | exact hx'y | exact hx'y'
  have hRB : (({x, x'} : Finset (Fin 5)), ({y, y'} : Finset (Fin 4))) ∈ rects B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmemA, hmemB⟩, ?_⟩
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;>
      first | exact hxyB | exact hxy'B | exact hx'yB | exact hx'y'B
  exact Finset.disjoint_left.mp h hRA hRB

/-- 14c2 -/
theorem and_six (v a b c d e f : ℕ) :
    v &&& (a ||| (b ||| (c ||| (d ||| (e ||| f))))) = 0 ↔
      (v &&& a = 0 ∧ v &&& b = 0 ∧ v &&& c = 0 ∧ v &&& d = 0 ∧ v &&& e = 0 ∧ v &&& f = 0) := by
  simp only [Nat.and_or_distrib_left, Nat.or_eq_zero_iff]

/-- 14c3 -/
theorem lcode_cm (A : Finset (Fin 5 × Fin 4)) : (info A).1 =
    piece 0 (maskOf (col A 0 ∩ col A 1)) ||| (piece 1 (maskOf (col A 0 ∩ col A 2)) |||
     (piece 2 (maskOf (col A 1 ∩ col A 2)) ||| (piece 3 (maskOf (col A 0 ∩ col A 3)) |||
      (piece 4 (maskOf (col A 1 ∩ col A 3)) ||| piece 5 (maskOf (col A 2 ∩ col A 3)))))) := by
  simp only [info, lcode, cm]
  rw [mask_inter, mask_inter, mask_inter, mask_inter, mask_inter, mask_inter]

/-- 14c4: one piece against the code of a layer. -/
theorem code_and_piece (A : Finset (Fin 5 × Fin 4)) (j : ℕ) (hj : j < 6) (T : Finset (Fin 5))
    (h0 : 0 ≠ j ∨ (T ∩ (col A 0 ∩ col A 1)).card ≤ 1) (h1 : 1 ≠ j ∨ (T ∩ (col A 0 ∩ col A 2)).card ≤ 1)
    (h2 : 2 ≠ j ∨ (T ∩ (col A 1 ∩ col A 2)).card ≤ 1) (h3 : 3 ≠ j ∨ (T ∩ (col A 0 ∩ col A 3)).card ≤ 1)
    (h4 : 4 ≠ j ∨ (T ∩ (col A 1 ∩ col A 3)).card ≤ 1) (h5 : 5 ≠ j ∨ (T ∩ (col A 2 ∩ col A 3)).card ≤ 1) :
    piece j (maskOf T) &&& (info A).1 = 0 := by
  rw [lcode_cm, and_six]
  exact ⟨piece_disj j hj 0 (by decide) _ _ (h0.imp_left Ne.symm),
    piece_disj j hj 1 (by decide) _ _ (h1.imp_left Ne.symm),
    piece_disj j hj 2 (by decide) _ _ (h2.imp_left Ne.symm),
    piece_disj j hj 3 (by decide) _ _ (h3.imp_left Ne.symm),
    piece_disj j hj 4 (by decide) _ _ (h4.imp_left Ne.symm),
    piece_disj j hj 5 (by decide) _ _ (h5.imp_left Ne.symm)⟩

/-- 14c -/
theorem info_disj (A B : Finset (Fin 5 × Fin 4)) (h : Disjoint (rects A) (rects B)) :
    (info A).1 &&& (info B).1 = 0 := by
  rw [lcode_cm B, and_six]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.and_comm]
    exact code_and_piece A 0 (by decide) _ (Or.inr (common_le_one B A h.symm 0 1 (by decide))) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  · rw [Nat.and_comm]
    exact code_and_piece A 1 (by decide) _ (Or.inl (by decide)) (Or.inr (common_le_one B A h.symm 0 2 (by decide))) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  · rw [Nat.and_comm]
    exact code_and_piece A 2 (by decide) _ (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (common_le_one B A h.symm 1 2 (by decide))) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  · rw [Nat.and_comm]
    exact code_and_piece A 3 (by decide) _ (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (common_le_one B A h.symm 0 3 (by decide))) (Or.inl (by decide)) (Or.inl (by decide))
  · rw [Nat.and_comm]
    exact code_and_piece A 4 (by decide) _ (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (common_le_one B A h.symm 1 3 (by decide))) (Or.inl (by decide))
  · rw [Nat.and_comm]
    exact code_and_piece A 5 (by decide) _ (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (common_le_one B A h.symm 2 3 (by decide)))

/-- 14d1 -/
theorem mem_bif {α : Type} (b : Bool) (l : List α) (x : α) (hb : b = true) (hx : x ∈ l) :
    x ∈ (bif b then l else []) := by
  subst hb; exact hx

/-- 14d2 -/
theorem pc_cm (A : Finset (Fin 5 × Fin 4)) (y : Fin 4) : cm A y ∈ r32 ∧ pc (cm A y) ≤ 5 := by
  have hf := mask_facts (col A y)
  refine ⟨hf.1, ?_⟩
  show pc (maskOf (col A y)) ≤ 5
  rw [hf.2.1]
  have hle : (col A y).card ≤ Fintype.card (Fin 5) := Finset.card_le_univ _
  rwa [Fintype.card_fin] at hle

/-- 14d3: `avoid` is complete, for general numbers. -/
theorem avoid_mem (v s a b c d : ℕ) (ha : a ∈ r32) (hb : b ∈ r32) (hc : c ∈ r32) (hd : d ∈ r32)
    (ka : pc a ≤ 5) (kb : pc b ≤ 5) (kc : pc c ≤ 5) (kd : pc d ≤ 5)
    (hs : s ≤ pc a + pc b + pc c + pc d) (h0 : v &&& piece 0 (a &&& b) = 0) (h1 : v &&& piece 1 (a &&& c) = 0)
    (h2 : v &&& piece 2 (b &&& c) = 0) (h3 : v &&& piece 3 (a &&& d) = 0) (h4 : v &&& piece 4 (b &&& d) = 0)
    (h5 : v &&& piece 5 (c &&& d) = 0) : (lcode a b c d, lcount a b c d, lsize a b c d) ∈ avoid v s := by
  unfold avoid
  refine List.mem_flatMap.mpr ⟨a, ha, mem_bif _ _ _ ?_ ?_⟩
  · exact Nat.ble_eq.mpr (by omega)
  · refine List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, ?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (by omega), Nat.beq_eq.mpr h0⟩
    · refine List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, ?_⟩
      · exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (by omega), Nat.beq_eq.mpr h1⟩
      · refine mem_bif _ _ _ ?_ ?_
        · exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (by omega), Nat.beq_eq.mpr h2⟩
        · refine List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, ?_⟩
          · exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (by omega), Nat.beq_eq.mpr h3⟩
          · refine mem_bif _ _ _ ?_ (List.mem_singleton.mpr rfl)
            exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hs, Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr h4, Nat.beq_eq.mpr h5⟩⟩

/-- 14d: the list `avoid v s` is complete. -/
theorem mem_avoid (A : Finset (Fin 5 × Fin 4)) (v s : ℕ) (hs : s ≤ A.card)
    (hv : v &&& (info A).1 = 0) : info A ∈ avoid v s := by
  simp only [info] at hv
  have hf := (and_six v _ _ _ _ _ _).mp hv
  refine avoid_mem v s _ _ _ _ ?_ ?_ ?_ ?_ ((pc_cm A 0).2) ((pc_cm A 1).2) ((pc_cm A 2).2)
    ((pc_cm A 3).2) ?_ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2
  · exact (pc_cm A 0).1
  · exact (pc_cm A 1).1
  · exact (pc_cm A 2).1
  · exact (pc_cm A 3).1
  · have hsz : s ≤ lsize (cm A 0) (cm A 1) (cm A 2) (cm A 3) := by
      rw [← info_size] at hs
      exact hs
    exact hsz

/-- 14e1 -/
theorem noPair_sound (G : List (ℕ × ℕ × ℕ)) (hG : noPair G = true) (g h : ℕ × ℕ × ℕ) (hg : g ∈ G) (hh : h ∈ G)
    (h14 : 14 ≤ g.2.2) (hgh : g.2.2 + h.2.2 = 28) (d : g.1 &&& h.1 = 0) : False := by
  unfold noPair at hG
  have hf := List.all_eq_true.mp hG g (List.mem_filter.mpr ⟨hg, Nat.ble_eq.mpr h14⟩)
  have hhf := List.all_eq_true.mp hf h hh
  rw [hgh, d] at hhf
  exact absurd hhf (by decide)

/-- 14e: the search after the first layer is correct. -/
theorem step_sound (r : ℕ) (L : List (ℕ × ℕ × ℕ)) (hL : step r L = true) (p q g h : ℕ × ℕ × ℕ)
    (hp : p ∈ L) (hq : q ∈ L) (hg : g ∈ L) (hh : h ∈ L) (hp15 : p.2.2 = 15) (hq15 : q.2.2 = 15)
    (hrp : r ≤ p.2.1) (hpq : p.2.1 ≤ q.2.1) (h44 : r + p.2.1 + q.2.1 ≤ 44)
    (hg14 : 14 ≤ g.2.2) (hgh : g.2.2 + h.2.2 = 28)
    (dpq : p.1 &&& q.1 = 0) (dpg : p.1 &&& g.1 = 0) (dph : p.1 &&& h.1 = 0) (dqg : q.1 &&& g.1 = 0)
    (dqh : q.1 &&& h.1 = 0) (dgh : g.1 &&& h.1 = 0) : False := by
  unfold step at hL
  have hf := List.all_eq_true.mp hL p
      (List.mem_filter.mpr ⟨hp, by simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]; omega⟩)
  have hc1 : Nat.beq q.2.2 15 = true := Nat.beq_eq.mpr hq15
  have hc2 : Nat.ble p.2.1 q.2.1 = true := Nat.ble_eq.mpr hpq
  have hc3 : Nat.ble (r + p.2.1 + q.2.1) 44 = true := Nat.ble_eq.mpr h44
  have hc4 : Nat.beq (p.1 &&& q.1) 0 = true := Nat.beq_eq.mpr dpq
  have hcf : (Nat.beq q.2.2 15 && (Nat.ble p.2.1 q.2.1 && (Nat.ble (r + p.2.1 + q.2.1) 44 &&
      Nat.beq (p.1 &&& q.1) 0))) = true := by
    rw [hc1, hc2, hc3, hc4]; rfl
  have hg2 := List.all_eq_true.mp hf q
      (List.mem_filter.mpr ⟨hq, hcf⟩)
  have hgg : g ∈ (L.filter fun g => Nat.beq (p.1 &&& g.1) 0).filter fun g => Nat.beq (q.1 &&& g.1) 0 :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hg, Nat.beq_eq.mpr dpg⟩, Nat.beq_eq.mpr dqg⟩
  have hhh : h ∈ (L.filter fun g => Nat.beq (p.1 &&& g.1) 0).filter fun g => Nat.beq (q.1 &&& g.1) 0 :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hh, Nat.beq_eq.mpr dph⟩, Nat.beq_eq.mpr dqh⟩
  exact noPair_sound _ hg2 g h hgg hhh hg14 hgh dgh

/-- 14f -/
theorem three_mul_card_54 (A : Finset (Fin 5 × Fin 4)) : 3 * A.card ≤ (rects A).card + 34 := by
  have h := count_layer A 3 1
  have hc1 : Nat.choose 5 2 = 10 := by decide
  have hc2 : Nat.choose (1 + 1) 2 = 1 := by decide
  have hc3 : Nat.choose (3 + 1) 2 = 6 := by decide
  simp only [hc1, hc2, hc3] at h
  omega

/-- 14g1 -/
theorem lim_5_4_2 : Lim 5 4 2 30 := by
  have h1 : Lim 2 4 5 30 :=
    lim_count (a := 2) (b := 4) (c := 5) 1 2 30 (by decide)
  exact lim_swap (a := 4) (b := 5) (c := 2)
    (lim_rot (a := 2) (b := 4) (c := 5) h1)

/-- 14g2 -/
theorem lim_5_4_4 : Lim 5 4 4 60 := by
  exact lim_rot (a := 4) (b := 5) (c := 4)
    (lim_rot (a := 4) (b := 4) (c := 5) lim_4_4_5)

/-- 14h: a layer whose code is one of the three starting layers cannot be the first of five. -/
theorem no_five_of_start (A B C D E : Finset (Fin 5 × Fin 4)) (hA : check1 (cm A 0) (cm A 1) (cm A 2) (cm A 3) = true)
    (hB : B.card = 15) (hC : C.card = 15) (hD : 14 ≤ D.card) (hE : 13 ≤ E.card) (hDE : D.card + E.card = 28)
    (hAB : (rects A).card ≤ (rects B).card) (hBC : (rects B).card ≤ (rects C).card)
    (h44 : (rects A).card + (rects B).card + (rects C).card ≤ 44)
    (h : [A, B, C, D, E].Pairwise fun X Y => Disjoint (rects X) (rects Y)) : False := by
  have hL : step ((info A).2.1) (avoid ((info A).1) 13) = true := hA
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨hABp, hACp, hADp, hAEp⟩ := h.left
  obtain ⟨hBCp, hBDp, hBEp⟩ := h.right.left
  obtain ⟨hCDp, hCEp⟩ := h.right.right.left
  obtain ⟨hDEp⟩ := h.right.right.right
  have hp : info B ∈ avoid ((info A).1) 13 := mem_avoid B _ 13 (by omega) (info_disj A B hABp)
  have hq : info C ∈ avoid ((info A).1) 13 := mem_avoid C _ 13 (by omega) (info_disj A C hACp)
  have hg : info D ∈ avoid ((info A).1) 13 := mem_avoid D _ 13 (by omega) (info_disj A D hADp)
  have hh : info E ∈ avoid ((info A).1) 13 := mem_avoid E _ 13 (by omega) (info_disj A E hAEp)
  exact step_sound _ _ hL _ _ _ _ hp hq hg hh
    (by rw [info_size]; exact hB)
    (by rw [info_size]; exact hC)
    (by have ha := info_count A; have hb := info_count B; omega)
    (by have hb := info_count B; have hc := info_count C; omega)
    (by have ha := info_count A; have hb := info_count B; have hc := info_count C; omega)
    (by rw [info_size]; exact hD)
    (by have hd := info_size D; have he := info_size E; omega)
    (info_disj B C hBCp)
    (info_disj B D hBDp)
    (info_disj B E hBEp)
    (info_disj C D hCDp)
    (info_disj C E hCEp)
    (info_disj D E hDEp)

end TallBox.Mid
