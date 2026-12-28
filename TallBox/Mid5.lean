import TallBox.Mid4
import TallBox.Mid5Fin

/-! The 4 × 4 × 7 block. Statements by Claude, proofs by Clyde. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- The block `S` with its columns in another order. -/
def permY {c : ℕ} (σ : Equiv.Perm (Fin 4)) (S : Finset (Fin 4 × Fin 4 × Fin c)) :
    Finset (Fin 4 × Fin 4 × Fin c) :=
  univ.filter fun p => (p.1, σ p.2.1, p.2.2) ∈ S

/-- A box in a subset is also a box in the whole set. -/
theorem HasBox3_of_subset {a b c : ℕ} {T S : Finset (Fin a × Fin b × Fin c)}
    (hsub : T ⊆ S) (h : HasBox3 T) : HasBox3 S := by
  obtain ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx₁₂, hy₁₂, hz₁₂, m11, m12, m21, m22, m31, m32, m41,
    m42⟩ := h
  exact ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx₁₂, hy₁₂, hz₁₂,
    hsub m11, hsub m12, hsub m21, hsub m22, hsub m31, hsub m32, hsub m41, hsub m42⟩

/-- 13a -/
theorem card_permY {c : ℕ} (σ : Equiv.Perm (Fin 4)) (S : Finset (Fin 4 × Fin 4 × Fin c)) :
    (permY σ S).card = S.card := by
  classical
  apply Finset.card_bij (fun p _ => (p.1, σ p.2.1, p.2.2))
  · intro p hp
    simp only [permY, mem_filter, mem_univ] at hp
    exact hp.2
  · intro a₁ ha₁ a₂ ha₂ h
    simpa using congrArg (fun q => (q.1, σ.symm q.2.1, q.2.2)) h
  · intro b hb
    refine ⟨(b.1, σ.symm b.2.1, b.2.2), ?_, ?_⟩
    · show ((b.1, σ.symm b.2.1, b.2.2) : Fin 4 × Fin 4 × Fin c) ∈ permY σ S
      simp only [permY, mem_filter, mem_univ, true_and]
      simpa using hb
    · rcases b with ⟨u, v, w⟩
      have hgoal : ((u, σ.symm v, w) : Fin 4 × Fin 4 × Fin c).1 = u ∧
          (σ ((u, σ.symm v, w) : Fin 4 × Fin 4 × Fin c).2.1) = v ∧
          (u, σ.symm v, w).2.2 = w := ⟨rfl, by simp [Equiv.apply_symm_apply], rfl⟩
      simpa using hgoal

/-- 13b -/
theorem hasBox3_of_permY {c : ℕ} (σ : Equiv.Perm (Fin 4)) (S : Finset (Fin 4 × Fin 4 × Fin c))
    (h : HasBox3 (permY σ S)) : HasBox3 S := by
  obtain ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx₁₂, hy₁₂, hz₁₂, m11, m12, m21, m22, m31, m32, m41,
    m42⟩ := h
  -- Each membership in `permY σ S` is a membership `(xᵢ, σ yⱼ, zₖ) ∈ S`.
  have mem11 : (x₁, σ y₁, z₁) ∈ S := by simpa [permY] using m11
  have mem12 : (x₁, σ y₁, z₂) ∈ S := by simpa [permY] using m12
  have mem21 : (x₁, σ y₂, z₁) ∈ S := by simpa [permY] using m21
  have mem22 : (x₁, σ y₂, z₂) ∈ S := by simpa [permY] using m22
  have mem31 : (x₂, σ y₁, z₁) ∈ S := by simpa [permY] using m31
  have mem32 : (x₂, σ y₁, z₂) ∈ S := by simpa [permY] using m32
  have mem41 : (x₂, σ y₂, z₁) ∈ S := by simpa [permY] using m41
  have mem42 : (x₂, σ y₂, z₂) ∈ S := by simpa [permY] using m42
  have hne : σ y₁ ≠ σ y₂ := fun hcontra => hy₁₂.ne (σ.injective hcontra)
  rcases lt_or_gt_of_ne hne with hw | hw
  · exact ⟨x₁, x₂, σ y₁, σ y₂, z₁, z₂, hx₁₂, hw, hz₁₂,
      mem11, mem12, mem21, mem22, mem31, mem32, mem41, mem42⟩
  · exact ⟨x₁, x₂, σ y₂, σ y₁, z₁, z₂, hx₁₂, hw, hz₁₂,
      mem21, mem22, mem11, mem12, mem41, mem42, mem31, mem32⟩

/-- 13c: a column with 3 cells has exactly one empty cell. -/
theorem exists_empty (T : Finset (Fin 4)) (h : T.card = 3) : ∃ a, ∀ x, x ∈ T ↔ x ≠ a := by
  classical
  have hcomp : Tᶜ.card = 1 := by
    rw [card_compl, h]
    decide
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcomp
  refine ⟨a, ?_⟩
  intro x
  constructor
  · intro hx
    intro hxa
    have ha' : a ∉ T := by
      rw [← Finset.mem_compl, ha]
      simp
    exact ha' (hxa ▸ hx)
  · intro hxne
    by_contra hnotmem
    have : x ∈ Tᶜ := Finset.mem_compl.mpr hnotmem
    rw [ha] at this
    exact hxne (Finset.mem_singleton.mp this)

/-- 13d: a layer with 12 cells that reaches the bound is the layer `x ≠ y`, up to the order of the
columns. -/
theorem exists_perm (A : Finset (Fin 4 × Fin 4)) (h : 2 * A.card = (rects A).card + 18)
    (h12 : A.card = 12) : ∃ σ : Equiv.Perm (Fin 4), ∀ x y, (x, σ y) ∈ A ↔ x ≠ y := by
  classical
  have hrc : (rects A).card = 6 := by omega
  -- Each column has exactly one empty cell: the row `f y`.
  have hcol3 : ∀ y : Fin 4, (col A y).card = 3 := fun y => col_three_of_twelve A h h12 y
  have hex : ∀ y : Fin 4, ∃ a, ∀ x, x ∈ col A y ↔ x ≠ a :=
    fun y => exists_empty (col A y) (hcol3 y)
  choose f hf using hex
  -- So `A` is the filter of pairs `(x, y)` with `x ≠ f y`, which has only six rectangles.
  have hA : A = univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ f p.2 := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← mem_col]
    exact hf y x
  have hinj : Function.Injective f := by
    apply inj_of_six
    rw [← hA]
    exact hrc
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  refine ⟨(Equiv.ofBijective f hbij).symm, ?_⟩
  intro x y
  have hmem : (x, (Equiv.ofBijective f hbij).symm y) ∈ A ↔
      x ≠ f ((Equiv.ofBijective f hbij).symm y) := by
    rw [← mem_col]
    exact hf _ _
  have hfeq : f ((Equiv.ofBijective f hbij).symm y) = y :=
    Equiv.apply_symm_apply (Equiv.ofBijective f hbij) y
  rw [hmem, hfeq]

/-- 13e -/
theorem no_81_447 (S : Finset (Fin 4 × Fin 4 × Fin 7)) (hS : ¬ HasBox3 S) : S.card ≠ 81 := by
  intro hcard
  obtain ⟨k₀, hk₁₂⟩ := exists_twelve S hS hcard
  obtain ⟨σ, hσ⟩ :=
    exists_perm (lay S k₀)
      (block_tight_447 S hS hcard k₀) hk₁₂
  have hperm : ¬ HasBox3 (permY σ S) := by
    intro hbox
    exact hS (hasBox3_of_permY σ S hbox)
  exact no_81_of_diag (permY σ S) hperm
    (by rw [card_permY]; exact hcard)
    k₀ (by
        ext ⟨x, y⟩
        have h1 : ((x, y) : Fin 4 × Fin 4) ∈ lay (permY σ S) k₀ ↔ x ≠ y := by
          constructor
          · intro hp
            have hpm : ((x, σ y, k₀) : Fin 4 × Fin 4 × Fin 7) ∈ S := by
              simpa [permY] using (mem_filter.mp hp).2
            exact (hσ x y).mp (by simpa [lay] using hpm)
          · intro hne
            have hl : ((x, σ y) : Fin 4 × Fin 4) ∈ lay S k₀ := (hσ x y).mpr hne
            exact mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [permY] using (mem_filter.mp hl).2⟩
        exact h1.trans (Iff.symm (mem_diag x y)))

/-- 13f: a 4 × 4 × 7 block without a box has at most 80 cells. -/
theorem lim_4_4_7 : Lim 4 4 7 80 := by
  intro S hS
  by_contra hcontra
  simp only [not_le] at hcontra
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (by omega : 81 ≤ S.card)
  exact no_81_447 T (fun hbox => hS (HasBox3_of_subset hTsub hbox)) hTcard

/-- 13g: and 80 is possible. -/
theorem sizes3_4_4_7 : IsGreatest (Sizes3 4 4 7) 80 := by
  obtain ⟨h1, h2, h3⟩ := check447
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_4_4_7 S hS

end TallBox.Mid
