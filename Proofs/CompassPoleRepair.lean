import Proofs.CompassPoleReduction

/-! A missing power of known odd magnitude is uniquely recoverable anywhere in the word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def recoverPower (p n d : ℤ) : ℤ × ℤ :=
  (if |p| = d*penalty (2*n) then 2*n else 2*n+1, if p<0 then -d else d)

theorem power_eq {i k : ℤ} (hi : i≠0) (ho : i≠1) (hk : k≠0) :
    recoverPower (k*penalty i) (i/2) |k| = (i,k) := by
  have hp := (costs hi ho).pos
  simp only [recoverPower,abs_mul,abs_of_pos hp,mul_right_inj' (abs_ne_zero.mpr hk)]
  apply Prod.ext
  · dsimp only
    split
    next t =>
      have u : (i-2*(i/2))*(i+2*(i/2)-1) = 0 := by
        unfold penalty at t; linear_combination t
      rw [mul_eq_zero] at u
      omega
    next t =>
      have : i≠2*(i/2) := fun h => t (congrArg penalty h)
      omega
  · dsimp only
    rcases lt_or_gt_of_ne hk with e|e
    · rw [ite_eq_left (mul_neg_of_neg_of_pos e hp),abs_of_neg e,neg_neg]
    · rw [ite_eq_right (not_lt.mpr (mul_pos e hp).le),abs_of_pos e]

def repair (v w : Walk) (d : ℤ) : ℤ × ℤ :=
  recoverPower (-((accumulate v).p+(accumulate w).p))
    (oddCenter (collectData v) (collectData w)) d

theorem repair_eq {i k : ℤ} {v w : Walk} (hi : i≠0) (ho : i≠1) (hk : parity k= -1)
    (a : accepts (vec (Y v*generator i k*Y w))) : repair v w |k| = (i,k) := by
  have e := ((((correct_word v).mul (correct_gen i k)).mul (correct_word w)).test a).1
  simp only [combine,entry] at e
  have ht := (((reads_word v).mul (reads_gen i k)).mul (reads_word w)).check a
  rw [repair,← odd_hole (data_sign w) hk ht,
    show -((accumulate v).p+(accumulate w).p) = k*penalty i by omega]
  exact power_eq hi ho (by rintro rfl; contradiction)

theorem repair_unique {i k j l : ℤ} {v w : Walk} (hi : i≠0) (ho : i≠1)
    (hj : j≠0) (hr : j≠1) (hk : parity k= -1) (hl : Signed k l)
    (a : accepts (vec (Y v*generator i k*Y w)))
    (b : accepts (vec (Y v*generator j l*Y w))) : i=j ∧ k=l := by
  have e := repair_eq hj hr ((parity_eq hl).trans hk) b
  rw [show |l|=|k| by rcases hl with rfl|rfl <;> simp,repair_eq hi ho hk a] at e
  exact Prod.mk.inj e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
