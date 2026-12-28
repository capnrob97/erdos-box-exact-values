import TallBox.MidCore

/-! The 4 × 5 × 6 check cut into pieces: the definition for a part of the list, and joining two parts. Written by Bonnie. -/

namespace TallBox.Mid.Split8

def stepA_p_list (L : List (Nat × Nat × Nat)) (r : Nat) : List (Nat × Nat × Nat) :=
  L.filter fun p => Nat.beq p.2.2 15 && Nat.ble (2 * p.2.1 + 4 * r) 60

def partA (r : Nat) (ps : List (Nat × Nat × Nat))
    (L : List (Nat × Nat × Nat)) (G : List (Nat × Nat × Nat)) : Bool :=
  ps.all fun p =>
    (L.filter fun q => Nat.beq q.2.2 15 && (Nat.ble p.2.1 q.2.1 && (Nat.ble (p.2.1 + q.2.1 + 4 * r) 60 &&
        Nat.beq (p.1 &&& q.1) 0))).all fun q =>
      free 3 ((G.filter fun g => Nat.beq (p.1 &&& g.1) 0).filter fun g => Nat.beq (q.1 &&& g.1) 0)

theorem partA_eq_stepA (r : Nat) (L G : List (Nat × Nat × Nat)) :
  partA r (stepA_p_list L r) L G = stepA r L G :=
  by rfl

theorem stepA_of_partA (r : Nat) (L G : List (Nat × Nat × Nat))
  (h : partA r (stepA_p_list L r) L G = true) :
  stepA r L G = true := by
  have eq := partA_eq_stepA r L G
  rw [eq] at h
  exact h

theorem partA_join (r : Nat) (ps1 ps2 : List (Nat × Nat × Nat))
  (L G : List (Nat × Nat × Nat))
  (h1 : partA r ps1 L G = true) (h2 : partA r ps2 L G = true) :
  partA r (ps1 ++ ps2) L G = true := by
  dsimp [partA] at *
  rw [List.all_append]
  rw [Bool.and_eq_true]
  constructor <;> assumption

end TallBox.Mid.Split8
