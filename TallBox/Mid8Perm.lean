import TallBox.Mid8Check

/-! The first layers are two layers up to the order of rows and columns. Written by Claude. -/

namespace TallBox.Mid

theorem firsts14_perm : ∀ f ∈ firsts14, ∃ s ∈ [(7, 11, 29, 30), (7, 15, 25, 30)],
    ∃ σ : Equiv.Perm (Fin 4), ∃ τ : Equiv.Perm (Fin 5), ∀ x : Fin 5, ∀ y : Fin 4,
      ((τ x, σ y) ∈ layOf f.1 f.2.1 f.2.2.1 f.2.2.2 ↔ (x, y) ∈ layOf s.1 s.2.1 s.2.2.1 s.2.2.2) := by
  intro f hf
  simp only [firsts14, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(7, 11, 29, 30), by decide, ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩,
      ⟨![3, 4, 1, 2, 0], ![4, 2, 3, 0, 1], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩,
      ⟨![4, 2, 3, 1, 0], ![4, 3, 1, 2, 0], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩,
      ⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩,
      ⟨![4, 2, 3, 1, 0], ![4, 3, 1, 2, 0], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩,
      ⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩,
      ⟨![4, 2, 3, 1, 0], ![4, 3, 1, 2, 0], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 11, 29, 30), by decide, ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
      ⟨![2, 4, 1, 3, 0], ![4, 2, 0, 3, 1], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩,
      ⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩,
      ⟨![4, 1, 2, 3, 0], ![4, 1, 2, 3, 0], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
      ⟨![1, 3, 4, 2, 0], ![4, 0, 3, 1, 2], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩,
      ⟨![4, 2, 3, 1, 0], ![4, 3, 1, 2, 0], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩,
      ⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 11, 29, 30), by decide, ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
      ⟨![2, 3, 1, 4, 0], ![4, 2, 0, 1, 3], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
      ⟨![3, 1, 2, 4, 0], ![4, 1, 2, 0, 3], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
      ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩,
      ⟨![4, 0, 1, 3, 2], ![1, 2, 4, 3, 0], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
      ⟨![4, 0, 1, 3, 2], ![1, 2, 4, 3, 0], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩,
      ⟨![4, 0, 1, 3, 2], ![1, 2, 4, 3, 0], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩,
      ⟨![3, 0, 1, 4, 2], ![1, 2, 4, 0, 3], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩,
      ⟨![2, 0, 1, 4, 3], ![1, 2, 0, 4, 3], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
      ⟨![2, 0, 1, 4, 3], ![1, 2, 0, 4, 3], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 11, 29, 30), by decide, ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
      ⟨![0, 4, 2, 3, 1], ![0, 4, 2, 3, 1], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
      ⟨![0, 3, 4, 2, 1], ![0, 4, 3, 1, 2], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
      ⟨![0, 3, 4, 2, 1], ![0, 4, 3, 1, 2], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩,
      ⟨![0, 3, 4, 2, 1], ![0, 4, 3, 1, 2], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 11, 29, 30), by decide, ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
      ⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
      ⟨![0, 2, 3, 4, 1], ![0, 4, 1, 2, 3], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
      ⟨![0, 1, 2, 4, 3], ![0, 1, 2, 4, 3], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 15, 25, 30), by decide, ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
      ⟨![0, 1, 2, 4, 3], ![0, 1, 2, 4, 3], by decide, by decide⟩, by decide +kernel⟩
  · exact ⟨(7, 11, 29, 30), by decide, ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
      ⟨![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3], by decide, by decide⟩, by decide +kernel⟩

end TallBox.Mid
