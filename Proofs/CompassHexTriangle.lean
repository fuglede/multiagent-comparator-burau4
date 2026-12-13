import Proofs.CompassHexCut

/-! Three alternate directions form a directed triangle. Counting
one forward jump in each such triangle deals with the case left after
all opposite pairs have been removed. -/
namespace Burau4.Compass.Hex
open scoped Fin.CommRing
noncomputable section

def triangle (x y z : ℤ) := min (min (x*y) (z*x)) (y*z)

theorem triangle_rotate (x y z : ℤ) : triangle y z x = triangle x y z := by
  unfold triangle
  omega

theorem triangle_step {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    triangle (x+1) y z ≤ triangle x y z + y := by
  simp only [triangle,add_mul,mul_add,one_mul,mul_one]
  rcases le_total z y with h|h
  · omega
  · have := mul_le_mul_of_nonneg_left h hx
    rw [mul_comm x z] at this
    omega

theorem triangle_bound (w : Path) (a b c : Fin 6)
    (hab : a+2=b) (hbc : b+2=c) (hca : c+2=a) :
    triangle (h w a) (h w b) (h w c) ≤ bad w := by
  have hn (s : Path) (j : Fin 6) : 0 ≤ h s j := Nat.cast_nonneg _
  have hx : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    exact (by decide : ∀ i j k : Fin 6, i+2=j → j+2=k → k+2=i → i ≠ j ∧ j ≠ k ∧ k ≠ i)
      a b c hab hbc hca
  induction w with
  | nil => simp [triangle,h,bad]
  | cons i w ih =>
    rw [bad,ahead,h_cons,h_cons,h_cons]
    by_cases ha : i = a
    · subst i
      simp only [hab,hx.1,hx.2.2.symm,ite_true,ite_false,add_zero]
      linarith [triangle_step (z := h w c) (hn w a) (hn w b),hn w (a+1)]
    by_cases hb : i = b
    · subst i
      simp only [hbc,ha,hx.2.1,ite_true,ite_false,add_zero]
      rw [← triangle_rotate]
      rw [← triangle_rotate] at ih
      linarith [triangle_step (z := h w a) (hn w b) (hn w c),hn w (b+1)]
    by_cases hc : i = c
    · subst i
      simp only [hca,ha,hb,ite_true,ite_false,add_zero]
      rw [triangle_rotate (h w c+1)]
      rw [triangle_rotate (h w c)] at ih
      linarith [triangle_step (z := h w b) (hn w c) (hn w a),hn w (c+1)]
    simp only [ha,hb,hc,ite_false,add_zero]
    linarith [hn w (i+1),hn w (i+2)]


private theorem no_both {w : Path} (hn : ¬ HasPair w) (i : Fin 6) :
    h w i = 0 ∨ h w (i+3) = 0 := by
  simp only [h,Nat.cast_eq_zero,List.count_eq_zero]
  exact or_iff_not_imp_left.mpr fun hi hj => hn ⟨i,not_not.mp hi,hj⟩

theorem no_pair_score {w : Path} (hb : Balanced w) (hn : ¬ HasPair w) :
    score w ≤ 4*bad w := by
  have ha := no_both hn 0
  have he := no_both hn 1
  have hf := no_both hn 2
  norm_num at ha he hf
  have h0 (i) : 0 ≤ h w i := Nat.cast_nonneg _
  have := h0 0
  have := h0 1
  have := h0 2
  have := h0 3
  have := h0 4
  have := h0 5
  unfold Balanced at hb
  unfold score
  dsimp only
  by_cases hx : h w 0 ≥ h w 3
  · have hh := triangle_bound w 0 2 4 rfl rfl rfl
    have hc : h w 1 = 0 ∧ h w 3 = 0 ∧ h w 5 = 0 ∧ h w 2 = h w 0 ∧ h w 4 = h w 0 := by omega
    obtain ⟨h₁,h₃,h₅,h₂,h₄⟩ := hc
    simp [triangle,h₁,h₃,h₅,h₂,h₄] at hh ⊢
    linarith
  · have hh := triangle_bound w 1 3 5 rfl rfl rfl
    have hc : h w 0 = 0 ∧ h w 2 = 0 ∧ h w 4 = 0 ∧ h w 3 = h w 1 ∧ h w 5 = h w 1 := by omega
    obtain ⟨h₀,h₂,h₄,h₃,h₅⟩ := hc
    simp [triangle,h₀,h₂,h₄,h₃,h₅] at hh ⊢
    linarith

theorem score_bound (s : Path) (hb : Balanced s) : score s ≤ 4*bad s := by
  generalize he : s.length = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hn : HasPair s
    · obtain ⟨i,l,p,r,rfl⟩ := cut hn
      obtain ⟨ht,hh⟩ := cut_score hb
      have ha := ih (l++(p++r)).length (by simp at he ⊢; omega) _ ht rfl
      linarith only [ha,hh,cut_bad i l p r]
    · exact no_pair_score hb hn

end
end Burau4.Compass.Hex
