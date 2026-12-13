import Proofs.CompassMiddleLow

/-! The first nonzero score level and width four coincide, without a degree hypothesis. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {x : F2}

theorem small_score (e : V x=1) (t : -2 ≤ score x) (n : ¬represents x) :
    width (observable x)=4 := by
  have v := based e
  obtain ⟨p,f,m,a,b,c,hp,hf,hm⟩ := factors v
  have h := reduce_norm v.orbit a c
  have w : mom 0 (observable x)=2 := by
    rw [observable,b]
    norm_num [(moments_mul _ _).1,Modes.slope,mom_t,m_zero,hf]
  rw [score,observable,identity v.orbit a b c hf] at t
  apply le_antisymm _ (gap_iff.mpr n)
  by_cases u : (sq p).coeff 0≤2
  · have r := (small_energy hp u).unit
    rw [r,add_comm 1 (sq m),add_sub_cancel_right] at h
    rw [r,show (1:R).coeff 0=1 by simp] at t
    exact low_span (nonreference n) w hm h (by omega)
  have r := (small_energy hm (by omega)).unit
  rw [r,add_sub_cancel_right] at h
  rw [r,show (1:R).coeff 0=1 by simp] at t
  exact low_span (nonreference n) w hp h (by omega)

theorem score_four (e : V x=1) (w : width (observable x)=4) : score x= -2 := by
  have v := based e
  obtain ⟨p,f,m,a,b,c,hp,hf,hm⟩ := factors v
  obtain ⟨d,r⟩ := tiles w
  have t := congrArg (fun z : R => z.coeff 0) (tri_pair v a c r.norm)
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,tri_energy,
    show (1:R).coeff 0=1 by simp] at t
  rw [score,observable,identity v.orbit a b c hf]
  omega

theorem first_iff : -2 ≤ score x ∧ score x < 0 ↔ width (observable x)=4 := by
  obtain ⟨i,e⟩ := centre x
  rw [← score_left (-i),← observable_left (-i)]
  constructor
  · exact fun h => small_score e h.1 (mt score_nonneg_iff.mpr h.2.not_ge)
  intro w
  rw [score_four e w]
  decide

theorem minus_two_iff : score x= -2 ↔ width (observable x)=4 := by
  obtain ⟨i,e⟩ := centre x
  constructor
  · exact fun t => first_iff.mp (by rw [t]; decide)
  intro w
  rw [← score_left (-i)]
  exact score_four e (by rw [observable_left,w])

theorem trichotomy (x : F2) :
    (represents x ∧ score x=0 ∧ width (observable x)=1) ∨
    (score x= -2 ∧ width (observable x)=4) ∨
    (score x < -2 ∧ 5 ≤ width (observable x)) := by
  by_cases a : represents x
  · exact .inl ⟨a,score_zero a,width_one a⟩
  have := gap_iff.mpr a
  have r := lt_of_not_ge (mt score_nonneg_iff.mp a)
  by_cases b : -2 ≤ score x
  · have w := first_iff.mp ⟨b,r⟩
    exact .inr (.inl ⟨minus_two_iff.mpr w,w⟩)
  have h := mt (minus_two_iff (x:=x)).mpr (by omega)
  exact .inr (.inr ⟨by omega,by omega⟩)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
