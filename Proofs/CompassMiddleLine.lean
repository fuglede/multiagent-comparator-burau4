import Proofs.CompassMiddleSupport

/-! First moments synchronize the three monomials from the norm calculation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
variable {v : Col} {i j k : ℤ}

theorem sync (h : Based v) (a : Col.plus v=Resolve.weight*T i)
    (b : Col.flat v=Modes.slope*T k) (c : Col.minus v=Resolve.weight*T j) :
    i=k ∧ j=(-1)+k := by
  have r := congrArg (mom 1) a
  have t := congrArg (mom 1) b
  have s := congrArg (mom 1) c
  norm_num [Col.plus,Col.flat,Col.minus,Resolve.weight,Modes.slope,map_add,
    (moments_mul _ _).2,(moments_mul _ _).1,mom_t,m_zero,m_one,h.snd,h.last] at r t s
  omega

theorem line (h : Based v) (b : Col.flat v=Modes.slope*T k) : v.x=0 ∧ v.y=0 := by
  obtain ⟨p,_,m,a,_,c,hp,_,hm⟩ := factors h
  have t := binary h.orbit a c (by rw [b,mul_comm,sq_shift])
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := binary_units hp hm t
  obtain ⟨rfl,rfl⟩ := sync h a b c
  rw [T_add] at c
  have e := x_formula origin
  have r := y_formula origin
  have u : Col.plus origin=Resolve.weight := by simp [Col.plus,origin,Resolve.weight]
  have w : Col.minus origin=T (-1)*Resolve.weight := by simp [Col.minus,origin,Resolve.weight]
  have s : Col.flat origin=Modes.slope := by simp [Col.flat,origin,Modes.slope]
  rw [u,w,s,show origin.x=0 from rfl,mul_zero] at e
  rw [u,w,s,show origin.y=0 from rfl,mul_zero] at r
  constructor
  · apply mul_left_cancel₀ denom_peak.ne
    rw [x_formula,a,b,c,mul_zero]
    linear_combination -T i*e
  apply mul_left_cancel₀ denom_peak.ne
  rw [y_formula,a,b,c,mul_zero]
  linear_combination -T i*r

theorem narrow_axis {x : F2} (e : V x=1) (w : width (observable x) ≤ 1) :
    ∃ k : ℤ, X x = X (axisGen^k) := by
  have h := based e
  obtain ⟨_,f,_,_,b,_,_,hf,_⟩ := factors h
  rw [observable,b] at w
  obtain ⟨k,rfl⟩ := narrow_unit hf w
  exact axis_of_line e (line h b).1 (line h b).2

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
