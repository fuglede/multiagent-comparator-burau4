import Proofs.TurnSteps

/-! A finite sign lemma for ten turns. A weak and a strict negative
sign assignment fulfilling both run and spacing constraints must
differ in at least two places. -/
namespace Burau4.TurnCollection.Interior
def span (a b c d e f : Bool) : Bool :=
  (a && b) || (b && c) || (c && d) || (d && e) || (e && f)

def covers (a b c d e f g h i j : Bool) : Bool :=
  span a b c d e f && span b c d e f g && span c d e f g h && span d e f g h i &&
  span e f g h i j && span f g h i j a && span g h i j a b && span h i j a b c &&
  span i j a b c d && span j a b c d e

private def edge (a b : Bool) : ℕ := if a = false ∧ b = true then 1 else 0
def changes (a b c d e f g h i j : Bool) : ℕ :=
  edge j a + (edge a b + (edge b c + (edge c d + (edge d e + (edge e f +
    (edge f g + (edge g h + (edge h i + (edge i j + 0)))))))))

private def exclude (a b c d e f g h i j : Bool) : Bool :=
  decide (changes a b c d e f g h i j < 3) || !(covers (!a) (!b) (!c) (!d) (!e) (!f) (!g) (!h) (!i) (!j))

private def clearOne (a b c d e f g h i j : Bool) (k : Fin 11) : Bool :=
  exclude (a && decide (k.val ≠ 0)) (b && decide (k.val ≠ 1)) (c && decide (k.val ≠ 2))
    (d && decide (k.val ≠ 3)) (e && decide (k.val ≠ 4)) (f && decide (k.val ≠ 5))
    (g && decide (k.val ≠ 6)) (h && decide (k.val ≠ 7)) (i && decide (k.val ≠ 8))
    (j && decide (k.val ≠ 9))

private theorem masks : ∀ a b c d e f g h i j : Bool, covers a b c d e f g h i j = true →
    3 ≤ changes a b c d e f g h i j → ∀ k, clearOne a b c d e f g h i j k = true := by
  decide +kernel

def Covered (x : Fin 10 → Bool) : Prop :=
  covers (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) = true

theorem starts_eq (x : Fin 10 → Bool) :
    (Peak.starts x).card =
      changes (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) := by
  rw [Peak.starts,Finset.card_filter]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  rfl

theorem two_zeros (d : Fin 10 → ℤ)
    (hw : Covered fun i => decide (d i ≤ 0))
    (hs : Covered fun i => !decide (d i < 0))
    (hw' : 2 < (Peak.starts fun i => decide (d i ≤ 0)).card)
    (hs' : 2 < (Peak.starts fun i => decide (d i < 0)).card) :
    ∃ i j, i ≠ j ∧ d i = 0 ∧ d j = 0 := by
  by_contra! h
  have hk : ∃ k : Fin 11, ∀ i : Fin 10, d i = 0 ↔ k.val = i.val := by
    by_cases he : ∃ i, d i = 0
    · obtain ⟨i,hi⟩ := he
      refine ⟨i.castSucc,fun j => ⟨?_,?_⟩⟩
      · intro hj
        have : i = j := by by_contra hn; exact h i j hn hi hj
        exact congrArg Fin.val this
      · intro hh
        rwa [← (show i = j from Fin.ext hh)]
    · push Not at he
      exact ⟨10,fun i => iff_of_false (he i) (by change 10 ≠ i.val; omega)⟩
  obtain ⟨k,hk⟩ := hk
  let w (i : Fin 10) := decide (d i ≤ 0)
  let s (i : Fin 10) := decide (d i < 0)
  have he (i : Fin 10) : (w i && decide (k.val ≠ i.val)) = s i := by
    simp [w,s,← hk i,lt_iff_le_and_ne]
  rw [starts_eq] at hw' hs'
  have hf := masks (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) hw hw' k
  change exclude (w 0 && decide (k.val ≠ (0 : Fin 10).val)) (w 1 && decide (k.val ≠ (1 : Fin 10).val))
    (w 2 && decide (k.val ≠ (2 : Fin 10).val)) (w 3 && decide (k.val ≠ (3 : Fin 10).val))
    (w 4 && decide (k.val ≠ (4 : Fin 10).val)) (w 5 && decide (k.val ≠ (5 : Fin 10).val))
    (w 6 && decide (k.val ≠ (6 : Fin 10).val)) (w 7 && decide (k.val ≠ (7 : Fin 10).val))
    (w 8 && decide (k.val ≠ (8 : Fin 10).val)) (w 9 && decide (k.val ≠ (9 : Fin 10).val)) = true at hf
  unfold Covered at hs
  simp only [he,exclude,s,hs,Bool.not_true,Bool.or_false,decide_eq_true_eq] at hf
  omega

end Burau4.TurnCollection.Interior
