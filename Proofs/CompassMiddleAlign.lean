import Proofs.CompassMiddleCodes

/-! For based columns the three apparent translation freedoms collapse to a common shift. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
variable {x y : F2} {c : Code} {f g h : R} {v u : Col}

theorem Translate.compare (a : Translate f h) (b : Translate g h) :
    ∃ k : ℤ, f=T k*g := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,e⟩ := b
  exact ⟨-i+j,by rw [T_add,mul_assoc,e,← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul]⟩

theorem align (a : Based v) (b : Based u) {i j k : ℤ}
    (p : Col.plus v=T i*Col.plus u) (f : Col.flat v=T k*Col.flat u)
    (m : Col.minus v=T j*Col.minus u) : i=k ∧ j=k := by
  have r := congrArg (mom 1) p
  have t := congrArg (mom 1) f
  have s := congrArg (mom 1) m
  norm_num [Col.plus,Col.flat,Col.minus,map_add,(moments_mul _ _).2,(moments_mul _ _).1,
    mom_t,m_zero,m_one,a.snd,a.last,b.fst,b.snd,b.last] at r t s
  omega

theorem Tagged.align_col (a : Tagged x c) (b : Tagged y c) :
    ∃ k : ℤ, ∀ i, X x i 2=T k*X y i 2 := by
  obtain ⟨i,p⟩ := a.2.2.1.compare b.2.2.1
  obtain ⟨j,m⟩ := a.2.2.2.compare b.2.2.2
  obtain ⟨k,f⟩ := a.2.1.compare b.2.1
  unfold observable at f
  obtain ⟨hi,hj⟩ := align (based a.1) (based b.1) p f m
  subst j k
  refine ⟨i,?_⟩
  intro l
  apply mul_left_cancel₀ denom_peak.ne
  rw [mul_left_comm Modes.denom]
  fin_cases l
  · change Modes.denom*(tailCol x).x=T i*(Modes.denom*(tailCol y).x)
    rw [x_formula,x_formula,p,f,m]
    ring
  · change Modes.denom*(tailCol x).y=T i*(Modes.denom*(tailCol y).y)
    rw [y_formula,y_formula,p,f,m]
    ring
  change Modes.denom*(tailCol x).c=T i*(Modes.denom*(tailCol y).c)
  rw [c_formula,c_formula,p,f,m]
  ring

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
