import Proofs.CompassMiddleMask

/-! Compute a sum of autocorrelations by two integral coefficient energies. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Pole
variable {v : Col} {p f m : R}

theorem reduce_norm (u : Descent.Orbit v) (a : Col.plus v=Resolve.weight*p)
    (b : Col.minus v=Resolve.weight*m) :
    sq (Col.flat v) = 1+1 + Resolve.weight*(sq p+sq m-1) := by
  have n := conserved u
  have z : Sides.S = -Resolve.weight := by simp [Sides.S,Resolve.weight,add_comm]
  have w : sq Resolve.weight = Resolve.weight*Resolve.weight := by
    simp [sq,Resolve.weight,add_comm]
  rw [z,a,b,square_product,square_product,w] at n
  apply mul_left_cancel₀ Resolve.weight_peak.ne
  linear_combination -n

theorem augments (e : Col.flat v=Modes.slope*f) (t : mom 0 f=1)
    (n : sq (Col.flat v) = 1+1+Resolve.weight*p) :
    mom 0 p=1 ∧ alt 0 p=1 := by
  have r : mom 0 (invert f)=mom 0 f := by
    clear e t
    induction f using LaurentPolynomial.induction_on' with
    | add a b ia ib => rw [map_add,map_add,map_add,ia,ib]
    | C_mul_T i a =>
      rw [show LaurentPolynomial.C a*T i=a • (T i:R) by simp [zsmul_eq_mul],
        map_zsmul,map_zsmul,map_zsmul,invert_T,mom_t,mom_t,pow_zero,pow_zero]
  rw [e,sq,map_mul] at n
  have a := congrArg (mom 0) n
  have b := congrArg (alt 0) n
  rw [map_add (mom 0) (1+1),map_add (mom 0) 1 1] at a
  rw [map_add (alt 0) (1+1),map_add (alt 0) 1 1] at b
  norm_num [Modes.slope,Resolve.weight,invert_T,(moments_mul _ _).1,
    (alt_mul _ _).1,alt_T,alt_one,mom_t,m_zero,Pole.parity,r,t] at a b
  omega

theorem identity (u : Descent.Orbit v) (a : Col.plus v=Resolve.weight*p)
    (b : Col.flat v=Modes.slope*f) (c : Col.minus v=Resolve.weight*m) (t : mom 0 f=1) :
    sample (sq (Col.flat v))=2-(sq p).coeff 0-(sq m).coeff 0 := by
  have n := reduce_norm u a c
  obtain ⟨r,s⟩ := augments b t n
  have w := sample_mul (sq p+sq m-1)
  rw [r,s,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply,show (1:R).coeff 0=1 by simp] at w
  rw [n,map_add,map_add,sample_one]
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
