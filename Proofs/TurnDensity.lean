import Proofs.TurnFlanks

/-! Ten-position counting lemma. Only a binary mask is examined.
The strict comparisons are bounded above by eligible positions of
the weak mask and below by the maximum principle. -/
namespace Burau4.TurnCollection.Interior

def indicator (x : Bool) : ℕ := if x then 1 else 0
def total (a b c d e f g h i j : ℕ) :=
  a + (b + (c + (d + (e + (f + (g + (h + (i + (j + 0)))))))))

def eligible (a b c d e f g h i j : Bool) :=
  indicator (a && five b c d e f && five f g h i j)

def capacity (a b c d e f g h i j : Bool) :=
  total (eligible a b c d e f g h i j) (eligible b c d e f g h i j a)
    (eligible c d e f g h i j a b) (eligible d e f g h i j a b c)
    (eligible e f g h i j a b c d) (eligible f g h i j a b c d e)
    (eligible g h i j a b c d e f) (eligible h i j a b c d e f g)
    (eligible i j a b c d e f g h) (eligible j a b c d e f g h i)

def mass (a b c d e f g h i j : Bool) :=
  total (indicator a) (indicator b) (indicator c) (indicator d) (indicator e)
    (indicator f) (indicator g) (indicator h) (indicator i) (indicator j)

private theorem binary : ∀ a b c d e f g h i j : Bool,
    3 ≤ changes a b c d e f g h i j → 3 ≤ capacity a b c d e f g h i j →
    changes a b c d e f g h i j = 3 ∧
    6 ≤ mass a b c d e f g h i j ∧ mass a b c d e f g h i j ≤ 7 := by
  decide +kernel

theorem flank.le {a b c d e f g h i j : ℤ} (h' : flank a b c d e f g h i j) :
    indicator (decide (a < 0)) ≤ eligible (decide (a ≤ 0)) (decide (b ≤ 0))
      (decide (c ≤ 0)) (decide (d ≤ 0)) (decide (e ≤ 0)) (decide (f ≤ 0))
      (decide (g ≤ 0)) (decide (h ≤ 0)) (decide (i ≤ 0)) (decide (j ≤ 0)) := by
  by_cases hn : a < 0
  · obtain ⟨hl,hr⟩ := h' hn
    simp [indicator,eligible,hn,hn.le,hl,hr]
  · simp [indicator,hn]

def weight (x : Fin 10 → Bool) : ℕ := (Finset.univ.filter fun i => x i).card

private theorem weight_eq (x : Fin 10 → Bool) :
    weight x = mass (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) := by
  rw [weight,Finset.card_filter]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  rfl

def room (x : Fin 10 → Bool) : ℕ :=
  capacity (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)

theorem density (x y : Fin 10 → Bool)
    (hx : 2 < (Peak.starts x).card) (hy : 2 < (Peak.starts y).card)
    (hf : weight y ≤ room x) :
    (Peak.starts x).card = 3 ∧ 6 ≤ weight x ∧ weight x ≤ 7 := by
  have he : (Peak.starts y).card ≤ weight y := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.2⟩
  rw [starts_eq] at hx ⊢
  rw [weight_eq]
  exact binary _ _ _ _ _ _ _ _ _ _ hx (le_trans (show 3 ≤ _ from hy) (he.trans hf))

theorem enough_room (d : Fin 10 → ℤ)
    (h0 : flank (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (d 9))
    (h1 : flank (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (d 9) (d 0))
    (h2 : flank (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (d 9) (d 0) (d 1))
    (h3 : flank (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (d 9) (d 0) (d 1) (d 2))
    (h4 : flank (d 4) (d 5) (d 6) (d 7) (d 8) (d 9) (d 0) (d 1) (d 2) (d 3))
    (h5 : flank (d 5) (d 6) (d 7) (d 8) (d 9) (d 0) (d 1) (d 2) (d 3) (d 4))
    (h6 : flank (d 6) (d 7) (d 8) (d 9) (d 0) (d 1) (d 2) (d 3) (d 4) (d 5))
    (h7 : flank (d 7) (d 8) (d 9) (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6))
    (h8 : flank (d 8) (d 9) (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7))
    (h9 : flank (d 9) (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8)) :
    weight (fun i => decide (d i < 0)) ≤ room (fun i => decide (d i ≤ 0)) := by
  rw [weight_eq]
  exact Nat.add_le_add h0.le (Nat.add_le_add h1.le (Nat.add_le_add h2.le
    (Nat.add_le_add h3.le (Nat.add_le_add h4.le (Nat.add_le_add h5.le
    (Nat.add_le_add h6.le (Nat.add_le_add h7.le (Nat.add_le_add h8.le
    (Nat.add_le_add h9.le le_rfl)))))))))

end Burau4.TurnCollection.Interior
