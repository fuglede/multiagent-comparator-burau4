import Proofs.CompassBalancePermit

/-! On the last column a fixed turn size works for either sign of each jump. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate

variable {i j k m : ℤ} {x : F2}

theorem read_last (i j k : ℤ) (x : F2) :
    look j (crossGen^j*(axisGen^k*x)) =
      Col.run j.natAbs (pivot (Crest.flip i j) (power j k) (look i x)) := by
  rw [last_read]
  by_cases a : i<0 <;> by_cases b : j<0 <;>
    simp [look,a,b,last_axis,power,Crest.flip,pivot,Col.swap,Col.change]

def Passes (m j : ℤ) (x : F2) := Permit m j.natAbs (look j x)

theorem Passes.begin (h : j≠0) (m r : ℤ) : Passes m j (crossGen^j*axisGen^r) := by
  rw [Passes,last_read]
  have e : look j (axisGen^r) = origin := by
    unfold look
    split <;> simp [tailCol,axis_matrix,diagonalStep,origin,Col.swap]
  rw [e]
  exact (ready_start (by omega : 0<j.natAbs)).permit _ _

theorem Passes.prepend (p : Passes m i x) (hm : 3≤m) (ek : |k|=m)
    (hj : j≠0) (s : 4≤|j|+|i|) :
    Passes m j (crossGen^j*(axisGen^k*x)) := by
  rw [Passes,read_last i]
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at s
  exact Permit.step p hm ((abs_power j k).trans ek) _ (by omega) (by omega)

theorem Passes.off (p : Passes m i x) :
    X x 0 2 ≠ 0 ∨ X x 1 2 ≠ 0 := by
  have t := Permit.nonzero p
  unfold look at t
  split at t
  · exact .inr t
  exact .inl t

theorem Passes.distinct (p : Passes m i x) (k : ℤ) :
    rho (foldFree x) ≠ rho (foldFree (axisGen^k)) := by
  intro t
  have h := p.off
  simp [rho_eq.mpr t,axis_matrix,diagonalStep] at h

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
