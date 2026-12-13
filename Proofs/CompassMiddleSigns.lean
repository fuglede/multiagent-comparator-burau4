import Proofs.CompassMiddleScore

/-! Every other image has a negative correlation and an opposite-sign coefficient pair. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {x : F2} {f : R}

def negativeLag (f : R) :=
  ∃ k : ℤ, 0<k ∧ k%4=3 ∧ (sq f).coeff k<0

def opposite (f : R) :=
  ∃ i j : ℤ, j < i ∧ (i-j)%4=3 ∧ f.coeff i*f.coeff j<0

theorem symmetric (f : R) (k : ℤ) : (sq f).coeff |k|=(sq f).coeff k := by
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,← invert_apply,sq,map_mul,
      show invert (invert f)=f by ext; simp [invert_apply],mul_comm]

theorem lag_of_neg (e : sample (sq f)<0) : negativeLag f := by
  rw [sample_sum] at e
  by_contra n
  apply e.not_ge
  apply Finset.sum_nonneg
  intro i _
  unfold mask
  split
  next h =>
    rw [mul_one]
    by_contra! w
    exact n ⟨|i|,by have := abs_nonneg i; omega,h,by rw [symmetric]; exact w⟩
  simp

theorem opposite_of_lag (e : negativeLag f) : opposite f := by
  obtain ⟨k,hk,h,t⟩ := e
  rw [sq,AddMonoidAlgebra.coeff_mul] at t
  by_contra n
  apply t.not_ge
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  dsimp only
  split
  next z =>
    rw [invert_apply]
    by_contra! w
    exact n ⟨i,-j,by omega,by omega,w⟩
  exact le_rfl

theorem opposite_iff : opposite (observable x) ↔ ¬represents x := by
  constructor
  · intro e h
    rw [exact_value h] at e
    obtain ⟨i,j,_,_,n⟩ := e
    have pos (k : ℤ) : 0 ≤ Modes.slope.coeff k := by
      rw [Modes.slope,← T_zero,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
      change 0 ≤ Finsupp.single 0 (1:ℤ) k + Finsupp.single (-1) (1:ℤ) k
      simp only [Finsupp.single_apply]
      split_ifs <;> decide
    exact n.not_ge (mul_nonneg (pos i) (pos j))
  exact fun n => opposite_of_lag (lag_of_neg (lt_of_not_ge (mt score_nonneg_iff.mp n)))

theorem faithful_iff_opposite :
    Faithful ↔ ∀ x : F2, ¬simple x → opposite (observable x) := by
  simp only [faithful_iff_recognize,opposite_iff,not_imp_not]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
