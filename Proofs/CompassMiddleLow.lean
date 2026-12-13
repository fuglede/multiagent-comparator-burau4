import Proofs.CompassMiddleSpan

/-! Low total energy forces nonzero correlations at both lags one and two. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {f g : R} {x : F2}

theorem read_lags (t : sq f=1+1+Resolve.weight*sq g) :
    (sq f).coeff 0=2+2*(sq g).coeff 1 ∧
    (sq f).coeff 1=(sq g).coeff 0+(sq g).coeff 2 := by
  have n : (sq g).coeff (-1)=(sq g).coeff 1 := (symmetric g (-1)).symm
  rw [t,Resolve.weight,add_mul]
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,shift_coeff,zero_sub,neg_neg,
    sub_self,n,show (1:R).coeff 0=1 by simp,show (1:R).coeff 1=0 by rw [← T_zero]; exact Finsupp.single_eq_of_ne (by decide)]
  norm_num
  omega

theorem low_span (a : mixed f) (b : mom 0 f=2) (c : mom 0 g=1)
    (t : sq f=1+1+Resolve.weight*sq g) (e : (sq g).coeff 0≤3) :
    width f ≤ 4 := by
  have w : (sq g).coeff 0=3 := by
    by_contra n
    have u := (small_energy c (by omega)).unit
    obtain ⟨r,_⟩ := read_lags t
    rw [u,show (1:R).coeff 1=0 by rw [← T_zero]; exact Finsupp.single_eq_of_ne (by decide)] at r
    have := a.energy
    omega
  have d := mixed_of_energy c w
  have := a.energy
  have := a.lag
  have := d.lag
  obtain ⟨r,s⟩ := read_lags t
  have u := span w (by omega) (by omega)
  have p := sq_ends (show g≠0 by intro z; simp [z] at c)
  have q : Col.Peak (sq g) (width g) := p.hi
  have n := (measure p).2.2.2
  rw [← high_sq,t,add_comm]
  have z : Col.Cap (1+1:R) 0 := peak_one.cap.add peak_one.cap le_rfl le_rfl
  rw [((Resolve.weight_peak.mul q).add z (by omega)).high_eq]
  omega

theorem nonreference (n : ¬represents x) : mixed (observable x) := by
  obtain ⟨i,u⟩ := negative_iff.mpr n
  obtain ⟨j,_,v⟩ := partner u
  exact ⟨⟨i,u⟩,⟨j,v⟩⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
