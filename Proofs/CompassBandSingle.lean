import Proofs.CompassBandInside

/-! The quadratic and cubic penalties recognize a single outlying label. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

def high (l : List ℤ) := ∀ j ∈ l, j ≠ 0 ∧ j ≠ 1

def sumP (l : List ℤ) := (l.map penalty).sum
def sumB (l : List ℤ) := (l.map bias).sum

theorem positive {i : ℤ} (h : i ≠ 0 ∧ i ≠ 1) : 0 < penalty i := by
  rw [penalty]
  rcases le_or_gt i 0 with hi|hi
  · exact mul_pos_of_neg_of_neg (by omega) (by omega)
  · exact mul_pos hi (by omega)

theorem high_cons {i : ℤ} {l : List ℤ} (h : high (i::l)) :
    0 < penalty i ∧ high l :=
  ⟨positive (h i (by simp)),fun j hj => h j (by simp [hj])⟩

theorem nonneg {l : List ℤ} (h : high l) : 0 ≤ sumP l ∧ (sumP l = 0 → l = []) := by
  induction l with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | cons i l ih =>
    obtain ⟨hp,hl⟩ := high_cons h
    have hu : 0 < sumP (i::l) := by
      simpa [sumP] using add_pos_of_pos_of_nonneg hp (ih hl).1
    exact ⟨hu.le,fun h => False.elim (hu.ne' h)⟩

def defect (j : ℤ) (l : List ℤ) :=
  (2*j-1)*((2*j-1)*sumP l - sumB l)

theorem split_defect (i j : ℤ) (l : List ℤ) :
    defect j (i::l) = defect j l + 2*((j-i)^2 + (penalty j - penalty i))*penalty i := by
  simp [defect,sumP,sumB,bias,penalty]
  ring

theorem defect_nonneg {l : List ℤ} {j : ℤ} (h : high l) (hp : sumP l ≤ penalty j) :
    0 ≤ defect j l := by
  induction l with
  | nil => simp [defect,sumP,sumB]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := high_cons h
    change penalty i + sumP l ≤ _ at hp
    have := (nonneg hl).1
    rw [split_defect]
    exact add_nonneg (ih hl (by omega)) (mul_nonneg
      (mul_nonneg (by decide) (add_nonneg (sq_nonneg _) (by omega))) hi.le)

theorem single {l : List ℤ} {j : ℤ} (h : high l) (hj : j ≠ 0 ∧ j ≠ 1)
    (hp : sumP l = penalty j) (hb : sumB l = bias j) : l = [j] := by
  have he : defect j l = 0 := by rw [defect,hp,hb,bias]; ring
  cases l with
  | nil => exact False.elim ((positive hj).ne (show 0 = penalty j from hp))
  | cons i l =>
    obtain ⟨hi,hl⟩ := high_cons h
    change penalty i + sumP l = _ at hp
    have hh := nonneg hl
    have hv := defect_nonneg (j := j) hl (by omega)
    rw [split_defect] at he
    have hi' : j = i := by
      by_contra hn
      have ha := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      have hd := mul_pos (mul_pos (by decide : (0:ℤ) < 2)
        (add_pos_of_pos_of_nonneg ha (show 0 ≤ penalty j - penalty i by omega))) hi
      omega
    subst i
    rw [hh.2 (by omega)]

end
end Burau4.Compass.Signal.Band
