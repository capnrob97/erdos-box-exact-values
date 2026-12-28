import TallBox

/-!
# Final check (FROZEN — do not edit)

Each `example` restates a result in terms of the frozen definitions in TallBox/Defs.lean.
If a theorem says anything weaker or different, this file fails to compile.
`#print axioms` must list only propext, Classical.choice and Quot.sound.
-/

open TallBox

/-- 1. Upper bound, for every block: a box-free set never exceeds the formula. -/
example {r : ℕ} (m s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i) (S : Finset (Cell m))
    (hS : BoxFree s S) : S.card ≤ formula m s :=
  TallBox.card_le_formula m s hs S hS

/-- 2. Exact value: each side is longer than `need`; for the last side, equal is enough. -/
example {r : ℕ} (m s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hm : ∀ k : Fin r, k.val + 1 < r → need m s k < m k)
    (hlast : ∀ k : Fin r, k.val + 1 = r → need m s k ≤ m k) :
    IsGreatest (Sizes m s) (formula m s) :=
  TallBox.isGreatest_formula m s hs hm hlast

/-- 3. One more direction, over any base with best value `z`: the general upper bound. -/
example {r : ℕ} (m s : Fin (r + 1) → ℕ) (hs : ∀ i, 1 ≤ s i) (z : ℕ)
    (hz : IsGreatest (Sizes (fun i : Fin r => m i.castSucc) (fun i => s i.castSucc)) z)
    (S : Finset (Cell m)) (hS : BoxFree s S) :
    S.card ≤ m (Fin.last r) * z + need m s (Fin.last r) :=
  TallBox.card_le_layers m s hs z hz S hS

/-- 4. For tall blocks, that bound is reached exactly when some base set with `z + 1` cells
has exactly one filled box. -/
example {r : ℕ} (m s : Fin (r + 1) → ℕ) (hs : ∀ i, 1 ≤ s i) (hlast : 2 ≤ s (Fin.last r))
    (hsm : ∀ i : Fin r, s i.castSucc ≤ m i.castSucc) (z : ℕ)
    (hz : IsGreatest (Sizes (fun i : Fin r => m i.castSucc) (fun i => s i.castSucc)) z)
    (htall : need m s (Fin.last r) ≤ m (Fin.last r)) :
    IsGreatest (Sizes m s) (m (Fin.last r) * z + need m s (Fin.last r)) ↔
      ∃ B : Finset (Cell (fun i : Fin r => m i.castSucc)),
        B.card = z + 1 ∧ OneBox (fun i => s i.castSucc) B :=
  TallBox.isGreatest_layers_iff m s hs hlast hsm z hz htall

/-- 5. Three dimensions, ordinary 8-corner boxes. -/
example (a b c : ℕ) (ha : 2 ≤ a) (hb : a.choose 2 < b)
    (hc : a.choose 2 * b.choose 2 ≤ c) :
    IsGreatest (Sizes3 a b c) (c * (b + a.choose 2) + a.choose 2 * b.choose 2) :=
  TallBox.isGreatest_sizes3 a b c ha hb hc

/-- 6. The smallest example with a 3 × 4 base. -/
example : IsGreatest (Sizes3 3 4 18) 144 := TallBox.sizes3_3_4_18

/-! ## Tall blocks on seven small bases that the formula above does not cover -/

/-- 7. Tall blocks on a 3 × 3 base. -/
example (c : ℕ) (hc : 3 ≤ c) : IsGreatest (Sizes3 3 3 c) (6 * c + 4) :=
  TallBox.Small.sizes3_3_3 c hc

/-- 8. Tall blocks on a 4 × 4 base. -/
example (c : ℕ) (hc : 8 ≤ c) : IsGreatest (Sizes3 4 4 c) (9 * c + 18) :=
  TallBox.Small.sizes3_4_4 c hc

/-- 9. Tall blocks on a 4 × 6 base. -/
example (c : ℕ) (hc : 40 ≤ c) : IsGreatest (Sizes3 4 6 c) (12 * c + 45) :=
  TallBox.Bases.sizes3_4_6 c hc

/-- 10. Tall blocks on a 5 × 6 base. -/
example (c : ℕ) (hc : 70 ≤ c) : IsGreatest (Sizes3 5 6 c) (14 * c + 75) :=
  TallBox.Bases.sizes3_5_6 c hc

/-- 11. Tall blocks on a 6 × 6 base. -/
example (c : ℕ) (hc : 75 ≤ c) : IsGreatest (Sizes3 6 6 c) (16 * c + 150) :=
  TallBox.Six.sizes3_6_6 c hc

/-- 12. Tall blocks on a 6 × 7 base. -/
example (c : ℕ) (hc : 69 ≤ c) : IsGreatest (Sizes3 6 7 c) (18 * c + 157) :=
  TallBox.Bases.sizes3_6_7 c hc

/-- 13. Tall blocks on a 7 × 7 base. -/
example (c : ℕ) (hc : 21 ≤ c) : IsGreatest (Sizes3 7 7 c) (21 * c + 147) :=
  TallBox.Bases.sizes3_7_7 c hc

/-! ## Middle-sized blocks: exact values, one block at a time -/

/-- 14. The 3 × 4 × 4 block. -/
example : IsGreatest (Sizes3 3 4 4) 37 :=
  TallBox.Mid.sizes3_3_4_4

/-- 15. The 3 × 4 × 5 block. -/
example : IsGreatest (Sizes3 3 4 5) 45 :=
  TallBox.Mid.sizes3_3_4_5

/-- 16. The 3 × 4 × 6 block. -/
example : IsGreatest (Sizes3 3 4 6) 53 :=
  TallBox.Mid.sizes3_3_4_6

/-- 17. The 3 × 5 × 5 block. -/
example : IsGreatest (Sizes3 3 5 5) 55 :=
  TallBox.Mid.sizes3_3_5_5

/-- 18. The 3 × 5 × 6 block. -/
example : IsGreatest (Sizes3 3 5 6) 65 :=
  TallBox.Mid.sizes3_3_5_6

/-- 19. The 3 × 6 × 6 block. -/
example : IsGreatest (Sizes3 3 6 6) 78 :=
  TallBox.Mid.sizes3_3_6_6

/-- 20. The 4 × 4 × 4 block. -/
example : IsGreatest (Sizes3 4 4 4) 49 :=
  TallBox.Mid.sizes3_4_4_4

/-- 21. The 4 × 4 × 5 block. -/
example : IsGreatest (Sizes3 4 4 5) 60 :=
  TallBox.Mid.sizes3_4_4_5

/-- 22. The 4 × 4 × 6 block. -/
example : IsGreatest (Sizes3 4 4 6) 70 :=
  TallBox.Mid.sizes3_4_4_6

/-- 23. The 4 × 4 × 7 block. -/
example : IsGreatest (Sizes3 4 4 7) 80 :=
  TallBox.Mid.sizes3_4_4_7

/-- 24. The 4 × 5 × 5 block. -/
example : IsGreatest (Sizes3 4 5 5) 72 :=
  TallBox.Mid.sizes3_4_5_5

/-- 25. The 4 × 5 × 6 block. -/
example : IsGreatest (Sizes3 4 5 6) 85 :=
  TallBox.Mid.sizes3_4_5_6

/-- 26. The 4 × 5 × 7 block. -/
example : IsGreatest (Sizes3 4 5 7) 97 :=
  TallBox.Thin.sizes3_4_5_7

/-- 27. An upper limit only: a box-free 6 × 6 × 6 cube has at most 151 filled cells. -/
example (S : Finset (Fin 6 × Fin 6 × Fin 6)) (hS : ¬ HasBox3 S) : S.card ≤ 151 :=
  TallBox.Mid.lim_6_6_6 S hS

/-! ## Thin blocks. `HasRect R`: all four corners of a rectangle in the layer `R` are filled. -/

example {b c : ℕ} (R : Finset (Fin b × Fin c)) :
    TallBox.Thin.HasRect R ↔ ∃ y₁ y₂ z₁ z₂, y₁ < y₂ ∧ z₁ < z₂ ∧
      (y₁, z₁) ∈ R ∧ (y₁, z₂) ∈ R ∧ (y₂, z₁) ∈ R ∧ (y₂, z₂) ∈ R := Iff.rfl

/-- 28. If a layer without a full rectangle has at most `z` cells, the limit `b * c + C(a,2) * z`
is reached exactly when there are `C(a,2)` such layers with `z` cells each, no two sharing a cell. -/
example {a b c z : ℕ} (ha : 1 ≤ a)
    (hz : ∀ R : Finset (Fin b × Fin c), ¬ TallBox.Thin.HasRect R → R.card ≤ z) :
    IsGreatest (Sizes3 a b c) (b * c + a.choose 2 * z) ↔
      ∃ R : Fin (a.choose 2) → Finset (Fin b × Fin c),
        (∀ i, ¬ TallBox.Thin.HasRect (R i)) ∧ (∀ i, (R i).card = z) ∧
          ∀ i j, i ≠ j → Disjoint (R i) (R j) :=
  TallBox.Thin.exact_iff_packing ha hz

/-- 29. A family of thin blocks: `q` is a prime power and `C(a,2) ≤ q`. -/
example {a q : ℕ} (ha : 1 ≤ a) (hq : IsPrimePow q) (h : a.choose 2 ≤ q) :
    IsGreatest (Sizes3 a (q ^ 2) (q ^ 2 + q))
      (q ^ 2 * (q ^ 2 + q) + a.choose 2 * (q ^ 2 * (q + 1))) :=
  TallBox.Thin.thin_formula ha hq h

#print axioms TallBox.card_le_formula
#print axioms TallBox.isGreatest_formula
#print axioms TallBox.card_le_layers
#print axioms TallBox.isGreatest_layers_iff
#print axioms TallBox.isGreatest_sizes3
#print axioms TallBox.sizes3_3_4_18
#print axioms TallBox.Small.sizes3_3_3
#print axioms TallBox.Small.sizes3_4_4
#print axioms TallBox.Bases.sizes3_4_6
#print axioms TallBox.Bases.sizes3_5_6
#print axioms TallBox.Six.sizes3_6_6
#print axioms TallBox.Bases.sizes3_6_7
#print axioms TallBox.Bases.sizes3_7_7
#print axioms TallBox.Mid.sizes3_3_4_4
#print axioms TallBox.Mid.sizes3_3_4_5
#print axioms TallBox.Mid.sizes3_3_4_6
#print axioms TallBox.Mid.sizes3_3_5_5
#print axioms TallBox.Mid.sizes3_3_5_6
#print axioms TallBox.Mid.sizes3_3_6_6
#print axioms TallBox.Mid.sizes3_4_4_4
#print axioms TallBox.Mid.sizes3_4_4_5
#print axioms TallBox.Mid.sizes3_4_4_6
#print axioms TallBox.Mid.sizes3_4_4_7
#print axioms TallBox.Mid.sizes3_4_5_5
#print axioms TallBox.Mid.sizes3_4_5_6
#print axioms TallBox.Thin.sizes3_4_5_7
#print axioms TallBox.Mid.lim_6_6_6
#print axioms TallBox.Thin.exact_iff_packing
#print axioms TallBox.Thin.thin_formula
