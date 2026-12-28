import TallBox.Six

/-! Middle-sized blocks: general limits (shaving off a layer, counting) and the first exact sizes. Statements by Claude, proofs by Clyde. -/

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Mid

/-- No box-free set of an `a × b × c` block has more than `M` cells. -/
def Lim (a b c M : ℕ) : Prop :=
  ∀ S : Finset (Fin a × Fin b × Fin c), ¬ HasBox3 S → S.card ≤ M

/-- Helper for 9a: Pascal step for `C(n+1,2)` without subtraction. -/
theorem choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_two_right, Nat.triangle_succ, ← Nat.choose_two_right]

/-- Helper for 9a: subtraction-free key identity `m² = 2·C(m,2) + m`. -/
theorem sq_eq_two_choose_add (m : ℕ) : m * m = 2 * m.choose 2 + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [choose_two_succ]
    have hexp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    omega

/-- Helper for 9a, case `t ≤ k`: with `k = t + d`, induct on the gap `d`. -/
theorem le_aux_fwd (t : ℕ) : ∀ d : ℕ,
    t * (t + d) ≤ (t + d).choose 2 + (t + 1).choose 2 := by
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have hc := choose_two_succ t
    have hsq := sq_eq_two_choose_add t
    omega
  | succ d ih =>
    have hc := choose_two_succ (t + d)
    ring_nf at ih hc ⊢
    nlinarith [ih, hc]

/-- Helper for 9a, case `k ≤ t`: with `t = k + d`, induct on the gap `d`. -/
theorem le_aux_rev (k : ℕ) : ∀ d : ℕ,
    (k + d) * k ≤ k.choose 2 + (k + d + 1).choose 2 := by
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have hc := choose_two_succ k
    have hsq := sq_eq_two_choose_add k
    omega
  | succ d ih =>
    have hc := choose_two_succ (k + d + 1)
    ring_nf at ih hc ⊢
    nlinarith [ih, hc]

/-- 9a -/
theorem mul_le_choose_two_add (t k : ℕ) : t * k ≤ k.choose 2 + (t + 1).choose 2 := by
  rcases le_total t k with hk | hk
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    subst hd
    exact le_aux_fwd t d
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    subst hd
    exact le_aux_rev k d

/-- 9b: the counting bound for one layer, with two free numbers `t` and `u`. -/
theorem count_layer {a b : ℕ} (A : Finset (Fin a × Fin b)) (t u : ℕ) :
    u * (t * A.card) ≤
      (rects A).card + a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2) := by
  classical
  -- Step 1: t * |A| = ∑_y t·k_y ≤ ∑_y C(k_y,2) + b·C(t+1,2), and the first sum is over pairs.
  have h1 : t * A.card ≤
      (∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card) +
        b * (t + 1).choose 2 := by
    calc t * A.card
        = ∑ y ∈ (univ : Finset (Fin b)), t * (col A y).card := by
            rw [← mul_sum, card_eq_sum_col]
      _ ≤ ∑ y ∈ (univ : Finset (Fin b)), ((col A y).card.choose 2 + (t + 1).choose 2) :=
            sum_le_sum fun y _ => mul_le_choose_two_add t (col A y).card
      _ = (∑ y ∈ (univ : Finset (Fin b)), (col A y).card.choose 2) +
          ∑ _y ∈ (univ : Finset (Fin b)), (t + 1).choose 2 := by
            rw [show (fun y => (col A y).card.choose 2 + (t + 1).choose 2)
                  = (fun y => (col A y).card.choose 2)
                    + fun _ => (t + 1).choose 2 from by ext; simp]
            exact Finset.sum_add_distrib
      _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card) +
          b * (t + 1).choose 2 := by
            rw [sum_both_card_eq_sum_choose_col]
            have hc : ∑ _y ∈ (univ : Finset (Fin b)), (t + 1).choose 2 =
                b * (t + 1).choose 2 := by
              rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
            rw [hc]
  -- Step 2: u · ∑_P d_P ≤ |rects A| + C(a,2)·C(u+1,2).
  have h2 : u * (∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card) ≤
      (rects A).card + a.choose 2 * (u + 1).choose 2 := by
    calc u * (∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card)
        = ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
            u * (both A P).card := by rw [← mul_sum]
      _ ≤ ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
            ((both A P).card.choose 2 + (u + 1).choose 2) :=
            sum_le_sum fun P _ => mul_le_choose_two_add u (both A P).card
      _ = (∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card.choose 2) +
          ∑ _P ∈ powersetCard 2 (univ : Finset (Fin a)), (u + 1).choose 2 := by
            rw [show (fun P => (both A P).card.choose 2 + (u + 1).choose 2)
                  = (fun P => (both A P).card.choose 2)
                    + fun _ => (u + 1).choose 2 from by ext; simp]
            exact Finset.sum_add_distrib
      _ = (rects A).card + a.choose 2 * (u + 1).choose 2 := by
            rw [← card_rects_eq_sum_choose_both]
            have hc : ∑ _P ∈ powersetCard 2 (univ : Finset (Fin a)), (u + 1).choose 2 =
                a.choose 2 * (u + 1).choose 2 := by
              rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_powersetCard,
                Finset.card_univ, Fintype.card_fin]
            rw [hc]
  -- Combine.
  have h3 : u * (t * A.card) ≤ u * ((∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
      (both A P).card) + b * (t + 1).choose 2) := Nat.mul_le_mul_left u h1
  rw [Nat.mul_add] at h3
  have h4 : u * ((∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card)) +
      u * (b * (t + 1).choose 2) ≤
      ((rects A).card + a.choose 2 * (u + 1).choose 2) + u * (b * (t + 1).choose 2) :=
    Nat.add_le_add_right h2 _
  have h5 : u * (t * A.card) ≤ (rects A).card + a.choose 2 * (u + 1).choose 2 +
      u * (b * (t + 1).choose 2) := by
    calc u * (t * A.card) ≤ u * ((∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
          (both A P).card)) + u * (b * (t + 1).choose 2) := h3
      _ ≤ (rects A).card + a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2) := h4
  exact h5

/-- 9c: the counting bound for a block. -/
theorem lim_count {a b c : ℕ} (t u M : ℕ)
    (h : a.choose 2 * b.choose 2 +
      c * (a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2)) < u * (t * (M + 1))) :
    Lim a b c M := by
  intro S hS
  classical
  have hstep1 : u * (t * S.card)
      = ∑ k ∈ (univ : Finset (Fin c)), u * (t * (lay S k).card) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← card_eq_sum_lay S]
  have hstep2 : (∑ k ∈ (univ : Finset (Fin c)), u * (t * (lay S k).card))
      ≤ ∑ k ∈ (univ : Finset (Fin c)),
        ((rects (lay S k)).card + a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2)) := by
    refine Finset.sum_le_sum ?_
    intro k _
    exact count_layer (lay S k) t u
  have hstep3 : (∑ k ∈ (univ : Finset (Fin c)),
        ((rects (lay S k)).card + a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2)))
      = (∑ k ∈ (univ : Finset (Fin c)), (rects (lay S k)).card)
        + ∑ _k ∈ (univ : Finset (Fin c)),
          (a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2)) := by
    have hfun : (fun k => (rects (lay S k)).card + a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2))
        = (fun k => (rects (lay S k)).card)
          + fun _ => (a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2)) := by
      ext k
      exact Nat.add_assoc _ _ _
    rw [hfun]
    exact Finset.sum_add_distrib
  have hstep4 : (∑ k ∈ (univ : Finset (Fin c)), (rects (lay S k)).card)
        + ∑ _k ∈ (univ : Finset (Fin c)),
          (a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2))
      ≤ a.choose 2 * b.choose 2 +
        c * (a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2)) := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    exact Nat.add_le_add_right (sum_rects_le S hS) _
  have hbig : u * (t * S.card) ≤
      a.choose 2 * b.choose 2 +
        c * (a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2)) := by
    have h13 : u * (t * S.card) ≤ ∑ k ∈ (univ : Finset (Fin c)),
        ((rects (lay S k)).card + a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2)) :=
      (le_of_eq hstep1).trans hstep2
    have h14 : u * (t * S.card) ≤ (∑ k ∈ (univ : Finset (Fin c)), (rects (lay S k)).card)
        + ∑ _k ∈ (univ : Finset (Fin c)),
          (a.choose 2 * (u + 1).choose 2 + u * (b * (t + 1).choose 2)) :=
      h13.trans (le_of_eq hstep3)
    exact h14.trans hstep4
  -- conclude
  by_contra hcon
  have hlt : M + 1 ≤ S.card := Nat.succ_le_of_lt (Nat.lt_of_not_le hcon)
  have hpow : u * (t * (M + 1)) ≤ u * (t * S.card) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left t hlt)
  linarith

/-- Helper for 9d: swap coordinates 1 and 2, as an equivalence. -/
def swapAB {a b c : ℕ} : Fin a × Fin b × Fin c ≃ Fin b × Fin a × Fin c :=
  { toFun := fun p => (p.2.1, (p.1, p.2.2))
    invFun := fun q => (q.2.1, (q.1, q.2.2))
    left_inv := by intro ⟨x, y, z⟩; rfl
    right_inv := by intro ⟨y, x, z⟩; rfl }

/-- 9d: the three directions can be exchanged. -/
theorem lim_swap {a b c M : ℕ} (h : Lim a b c M) : Lim b a c M := by
  intro S hS
  let T : Finset (Fin a × Fin b × Fin c) := univ.filter (fun p => swapAB (a := a) (b := b) (c := c) p ∈ S)
  have hTmem : ∀ p, p ∈ T ↔ swapAB (a := a) (b := b) (c := c) p ∈ S := by
    intro p; simp [T]
  -- helper: swapAB applied to an explicit triple reduces definitionally
  have hswap : ∀ (x : Fin a) (y : Fin b) (z : Fin c),
      swapAB (a := a) (b := b) (c := c) (x, y, z) = (y, x, z) := by
    intro x y z; rfl
  have himage : T.image (swapAB (a := a) (b := b) (c := c)) = S := by
    ext q
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hq⟩
      rw [← hq]
      exact (hTmem p).mp hp
    · intro hq
      refine ⟨swapAB.symm q, ?_, Equiv.apply_symm_apply _ _⟩
      exact (hTmem _).mpr (by rw [Equiv.apply_symm_apply]; exact hq)
  have hcard : T.card = S.card := by
    rw [← Finset.card_image_of_injective _ (swapAB (a := a) (b := b) (c := c)).injective, himage]
  have hT : ¬ HasBox3 T := by
    rintro ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx12, hy12, hz12, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    have s₁ : swapAB (a := a) (b := b) (c := c) (x₁, y₁, z₁) ∈ S := (hTmem _).mp h₁
    have s₂ : swapAB (a := a) (b := b) (c := c) (x₁, y₁, z₂) ∈ S := (hTmem _).mp h₂
    have s₃ : swapAB (a := a) (b := b) (c := c) (x₁, y₂, z₁) ∈ S := (hTmem _).mp h₃
    have s₄ : swapAB (a := a) (b := b) (c := c) (x₁, y₂, z₂) ∈ S := (hTmem _).mp h₄
    have s₅ : swapAB (a := a) (b := b) (c := c) (x₂, y₁, z₁) ∈ S := (hTmem _).mp h₅
    have s₆ : swapAB (a := a) (b := b) (c := c) (x₂, y₁, z₂) ∈ S := (hTmem _).mp h₆
    have s₇ : swapAB (a := a) (b := b) (c := c) (x₂, y₂, z₁) ∈ S := (hTmem _).mp h₇
    have s₈ : swapAB (a := a) (b := b) (c := c) (x₂, y₂, z₂) ∈ S := (hTmem _).mp h₈
    rw [hswap x₁ y₁ z₁] at s₁; rw [hswap x₁ y₁ z₂] at s₂
    rw [hswap x₁ y₂ z₁] at s₃; rw [hswap x₁ y₂ z₂] at s₄
    rw [hswap x₂ y₁ z₁] at s₅; rw [hswap x₂ y₁ z₂] at s₆
    rw [hswap x₂ y₂ z₁] at s₇; rw [hswap x₂ y₂ z₂] at s₈
    exact hS ⟨y₁, y₂, x₁, x₂, z₁, z₂, hy12, hx12, hz12, s₁, s₂, s₅, s₆, s₃, s₄, s₇, s₈⟩
  rw [← hcard]; exact h T hT

/-- Helper for 9d: cyclic rotation `(x, y, z) ↦ (y, z, x)`, as an equivalence. -/
def rotABC {a b c : ℕ} : Fin a × Fin b × Fin c ≃ Fin b × Fin c × Fin a :=
  { toFun := fun p => (p.2.1, (p.2.2, p.1))
    invFun := fun q => (q.2.2, (q.1, q.2.1))
    left_inv := by intro ⟨x, y, z⟩; rfl
    right_inv := by intro ⟨y, z, x⟩; rfl }

/-- 9d: the three directions can be rotated. -/
theorem lim_rot {a b c M : ℕ} (h : Lim a b c M) : Lim b c a M := by
  intro S hS
  let T : Finset (Fin a × Fin b × Fin c) := univ.filter (fun p => rotABC (a := a) (b := b) (c := c) p ∈ S)
  have hTmem : ∀ p, p ∈ T ↔ rotABC (a := a) (b := b) (c := c) p ∈ S := by
    intro p; simp [T]
  -- helper: rotABC applied to an explicit triple reduces definitionally
  have hrot : ∀ (x : Fin a) (y : Fin b) (z : Fin c),
      rotABC (a := a) (b := b) (c := c) (x, y, z) = (y, (z, x)) := by
    intro x y z; rfl
  have himage : T.image (rotABC (a := a) (b := b) (c := c)) = S := by
    ext q
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hq⟩
      rw [← hq]
      exact (hTmem p).mp hp
    · intro hq
      refine ⟨rotABC.symm q, ?_, Equiv.apply_symm_apply _ _⟩
      exact (hTmem _).mpr (by rw [Equiv.apply_symm_apply]; exact hq)
  have hcard : T.card = S.card := by
    rw [← Finset.card_image_of_injective _ (rotABC (a := a) (b := b) (c := c)).injective, himage]
  have hT : ¬ HasBox3 T := by
    rintro ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx12, hy12, hz12, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    have s₁ : rotABC (a := a) (b := b) (c := c) (x₁, y₁, z₁) ∈ S := (hTmem _).mp h₁
    have s₂ : rotABC (a := a) (b := b) (c := c) (x₁, y₁, z₂) ∈ S := (hTmem _).mp h₂
    have s₃ : rotABC (a := a) (b := b) (c := c) (x₁, y₂, z₁) ∈ S := (hTmem _).mp h₃
    have s₄ : rotABC (a := a) (b := b) (c := c) (x₁, y₂, z₂) ∈ S := (hTmem _).mp h₄
    have s₅ : rotABC (a := a) (b := b) (c := c) (x₂, y₁, z₁) ∈ S := (hTmem _).mp h₅
    have s₆ : rotABC (a := a) (b := b) (c := c) (x₂, y₁, z₂) ∈ S := (hTmem _).mp h₆
    have s₇ : rotABC (a := a) (b := b) (c := c) (x₂, y₂, z₁) ∈ S := (hTmem _).mp h₇
    have s₈ : rotABC (a := a) (b := b) (c := c) (x₂, y₂, z₂) ∈ S := (hTmem _).mp h₈
    rw [hrot x₁ y₁ z₁] at s₁; rw [hrot x₁ y₁ z₂] at s₂
    rw [hrot x₁ y₂ z₁] at s₃; rw [hrot x₁ y₂ z₂] at s₄
    rw [hrot x₂ y₁ z₁] at s₅; rw [hrot x₂ y₁ z₂] at s₆
    rw [hrot x₂ y₂ z₁] at s₇; rw [hrot x₂ y₂ z₂] at s₈
    exact hS ⟨y₁, y₂, z₁, z₂, x₁, x₂, hy12, hz12, hx12,
      s₁, s₅, s₂, s₆, s₃, s₇, s₄, s₈⟩
  rw [← hcard]; exact h T hT

/-- The block `S` without its layer `k`. -/
def drop {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin (c + 1))) (k : Fin (c + 1)) :
    Finset (Fin a × Fin b × Fin c) :=
  univ.filter (fun p => (p.1, p.2.1, k.succAbove p.2.2) ∈ S)

theorem lay_drop {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin (c + 1))) (k : Fin (c + 1))
    (i : Fin c) : lay (drop S k) i = lay S (k.succAbove i) := by
  ext ⟨x, y⟩
  simp [lay, drop]

theorem drop_noBox {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin (c + 1))) (hS : ¬ HasBox3 S)
    (k : Fin (c + 1)) : ¬ HasBox3 (drop S k) := by
  rintro ⟨x₁, x₂, y₁, y₂, z₁, z₂, hxlt, hylt, hzlt,
    h11, h12, h13, h14, h21, h22, h31, h32⟩
  simp only [drop, mem_filter, mem_univ, true_and] at *
  exact hS ⟨x₁, x₂, y₁, y₂, k.succAbove z₁, k.succAbove z₂, hxlt, hylt,
    Fin.succAbove_lt_succAbove_iff.mpr hzlt,
    h11, h12, h13, h14, h21, h22, h31, h32⟩

theorem card_drop {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin (c + 1))) (k : Fin (c + 1)) :
    (lay S k).card + (drop S k).card = S.card := by
  have h1 : (drop S k).card = ∑ i : Fin c, (lay S (k.succAbove i)).card := by
    calc (drop S k).card = ∑ i : Fin c, (lay (drop S k) i).card := card_eq_sum_lay _
      _ = ∑ i : Fin c, (lay S (k.succAbove i)).card := by
        congr 1; ext i; rw [lay_drop S k i]
  have h2 : S.card = ∑ i : Fin (c + 1), (lay S i).card := card_eq_sum_lay S
  have h3 : ∑ i : Fin (c + 1), (lay S i).card
      = (lay S k).card + ∑ i : Fin c, (lay S (k.succAbove i)).card :=
    Fin.sum_univ_succAbove _ k
  linarith

theorem mul_card_le {a b c M : ℕ} (h : Lim a b c M)
    (S : Finset (Fin a × Fin b × Fin (c + 1))) (hS : ¬ HasBox3 S) :
    c * S.card ≤ (c + 1) * M := by
  have hstep : ∀ k : Fin (c + 1), S.card ≤ (lay S k).card + M := by
    intro k
    have hd : ¬ HasBox3 (drop S k) := drop_noBox S hS k
    have hc : (lay S k).card + (drop S k).card = S.card := card_drop S k
    have hM : (drop S k).card ≤ M := h _ hd
    omega
  have hsum : ∑ k : Fin (c + 1), S.card ≤ ∑ k : Fin (c + 1), ((lay S k).card + M) :=
    Finset.sum_le_sum (fun k _ => hstep k)
  have hrw : ∑ k : Fin (c + 1), ((lay S k).card + M)
      = S.card + (c + 1) * M := by
    rw [Finset.sum_add_distrib, ← card_eq_sum_lay]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hl : ∑ k : Fin (c + 1), S.card = c * S.card + S.card := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  omega

/-- 9e: leave out one layer at a time. -/
theorem lim_shave {a b c M N : ℕ} (h : Lim a b c M) (hN : (c + 1) * M < c * (N + 1)) :
    Lim a b (c + 1) N := by
  intro S hS
  by_contra hgt
  push Not at hgt
  have hb := mul_card_le h S hS
  have hle : c * (N + 1) ≤ c * S.card :=
    Nat.mul_le_mul_left c (Nat.succ_le_of_lt hgt)
  omega

/-- 4 layers of a 3 × 4 base; bit `4 * x + y` of a number is cell `(x, y)`. -/
def layers344 : List ℕ := [3581, 2942, 3767, 2027]

set_option maxRecDepth 1000000 in
theorem check344 : layers344.length = 4 ∧ goodList 3 4 layers344 = true ∧
    (layers344.map (cells 3 4)).sum = 37 := by decide +kernel

/-- 5 layers of a 3 × 4 base; bit `4 * x + y` of a number is cell `(x, y)`. -/
def layers345 : List ℕ := [3835, 3454, 2941, 1999, 3030]

set_option maxRecDepth 1000000 in
theorem check345 : layers345.length = 5 ∧ goodList 3 4 layers345 = true ∧
    (layers345.map (cells 3 4)).sum = 45 := by decide +kernel

/-- 5 layers of a 3 × 5 base; bit `5 * x + y` of a number is cell `(x, y)`. -/
def layers355 : List ℕ := [16183, 22491, 31163, 24060, 27623]

set_option maxRecDepth 1000000 in
theorem check355 : layers355.length = 5 ∧ goodList 3 5 layers355 = true ∧
    (layers355.map (cells 3 5)).sum = 55 := by decide +kernel

/-- 6 layers of a 3 × 6 base; bit `6 * x + y` of a number is cell `(x, y)`. -/
def layers366 : List ℕ := [178103, 211933, 257623, 65402, 248315, 130477]

set_option maxRecDepth 1000000 in
theorem check366 : layers366.length = 6 ∧ goodList 3 6 layers366 = true ∧
    (layers366.map (cells 3 6)).sum = 78 := by decide +kernel

/-- 5 layers of a 4 × 4 base; bit `4 * x + y` of a number is cell `(x, y)`. -/
def layers445 : List ℕ := [32475, 32190, 56295, 47085, 60285]

set_option maxRecDepth 1000000 in
theorem check445 : layers445.length = 5 ∧ goodList 4 4 layers445 = true ∧
    (layers445.map (cells 4 4)).sum = 60 := by decide +kernel

/-- 6 layers of a 4 × 4 base; bit `4 * x + y` of a number is cell `(x, y)`. -/
def layers446 : List ℕ := [32475, 31725, 48510, 55102, 60855, 55019]

set_option maxRecDepth 1000000 in
theorem check446 : layers446.length = 6 ∧ goodList 4 4 layers446 = true ∧
    (layers446.map (cells 4 4)).sum = 70 := by decide +kernel

/-- 9f -/
theorem lim_2_5_5 : Lim 2 5 5 37 :=
  lim_count (a := 2) (b := 5) (c := 5) 1 2 37 (by decide)

/-- 9f -/
theorem lim_3_4_4 : Lim 3 4 4 37 :=
  lim_count (a := 3) (b := 4) (c := 4) 2 2 37 (by decide)

/-- 9f -/
theorem lim_3_4_5 : Lim 3 4 5 45 :=
  lim_count (a := 3) (b := 4) (c := 5) 2 2 45 (by decide)

/-- Helper for 9f: the 3 × 3 limit at height 6, from `sizes3_3_3`. -/
theorem Lim_3_3_6_40 : Lim 3 3 6 40 := by
  intro S hS
  exact (sizes3_3_3 6 (by norm_num)).2 ⟨S, hS, rfl⟩

/-- 9f -/
theorem lim_3_4_6 : Lim 3 4 6 53 := by
  have h1 : Lim 3 6 3 40 := lim_rot (a := 3) (b := 3) (c := 6) Lim_3_3_6_40
  have h2 : Lim 3 6 4 53 :=
    lim_shave (a := 3) (b := 6) (c := 3) (M := 40) (N := 53) h1 (by decide)
  have h3 : Lim 6 4 3 53 := lim_rot (a := 3) (b := 6) (c := 4) h2
  have h4 : Lim 4 3 6 53 := lim_rot (a := 6) (b := 4) (c := 3) h3
  exact lim_swap (a := 4) (b := 3) (c := 6) h4

/-- 9f -/
theorem lim_3_5_5 : Lim 3 5 5 55 := by
  have h1 : Lim 5 5 2 37 := lim_rot (a := 2) (b := 5) (c := 5) lim_2_5_5
  have h2 : Lim 5 5 3 55 :=
    lim_shave (a := 5) (b := 5) (c := 2) (M := 37) (N := 55) h1 (by decide)
  exact lim_rot (a := 5) (b := 3) (c := 5) (lim_rot (a := 5) (b := 5) (c := 3) h2)

/-- 9f -/
theorem lim_3_6_6 : Lim 3 6 6 78 :=
  lim_count (a := 3) (b := 6) (c := 6) 2 2 78 (by decide)

/-- 9f -/
theorem lim_4_4_4 : Lim 4 4 4 49 :=
  lim_shave (a := 4) (b := 4) (c := 3) (M := 37) (N := 49)
    (lim_rot (a := 3) (b := 4) (c := 4) lim_3_4_4) (by decide)

/-- 9f -/
theorem lim_4_4_5 : Lim 4 4 5 60 := by
  have h1 : Lim 4 5 3 45 := lim_rot (a := 3) (b := 4) (c := 5) lim_3_4_5
  have h2 : Lim 4 5 4 60 :=
    lim_shave (a := 4) (b := 5) (c := 3) (M := 45) (N := 60) h1 (by decide)
  have h3 : Lim 5 4 4 60 := lim_rot (a := 4) (b := 5) (c := 4) h2
  exact lim_rot (a := 5) (b := 4) (c := 4) h3

/-- 9f -/
theorem lim_4_4_6 : Lim 4 4 6 70 := by
  have h1 : Lim 4 6 3 53 := lim_rot (a := 3) (b := 4) (c := 6) lim_3_4_6
  have h2 : Lim 4 6 4 70 :=
    lim_shave (a := 4) (b := 6) (c := 3) (M := 53) (N := 70) h1 (by decide)
  have h3 : Lim 6 4 4 70 := lim_rot (a := 4) (b := 6) (c := 4) h2
  exact lim_rot (a := 6) (b := 4) (c := 4) h3

/-- 9f -/
theorem lim_6_6_6 : Lim 6 6 6 151 :=
  lim_count (a := 6) (b := 6) (c := 6) 4 2 151 (by decide)

/-- Helper for 9g: a good layer list gives a box-free set of that size. -/
theorem helper_sizes3 {a b : ℕ} {L : List ℕ} (h : goodList a b L = true) :
    (L.map (cells a b)).sum ∈ Sizes3 a b L.length :=
  ⟨ofList a b L, ofList_noBox a b L h, card_ofList a b L⟩

/-- 9g -/
theorem sizes3_3_4_4 : IsGreatest (Sizes3 3 4 4) 37 := by
  obtain ⟨h1, h2, h3⟩ := check344
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_3_4_4 S hS

/-- 9g -/
theorem sizes3_3_4_5 : IsGreatest (Sizes3 3 4 5) 45 := by
  obtain ⟨h1, h2, h3⟩ := check345
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_3_4_5 S hS

/-- 9g -/
theorem sizes3_3_5_5 : IsGreatest (Sizes3 3 5 5) 55 := by
  obtain ⟨h1, h2, h3⟩ := check355
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_3_5_5 S hS

/-- 9g -/
theorem sizes3_3_6_6 : IsGreatest (Sizes3 3 6 6) 78 := by
  obtain ⟨h1, h2, h3⟩ := check366
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_3_6_6 S hS

/-- 9g -/
theorem sizes3_4_4_5 : IsGreatest (Sizes3 4 4 5) 60 := by
  obtain ⟨h1, h2, h3⟩ := check445
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_4_4_5 S hS

/-- 9g -/
theorem sizes3_4_4_6 : IsGreatest (Sizes3 4 4 6) 70 := by
  obtain ⟨h1, h2, h3⟩ := check446
  refine ⟨by rw [← h3]; exact helper_sizes3 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact lim_4_4_6 S hS

end TallBox.Mid
