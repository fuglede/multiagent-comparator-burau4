import Proofs.CompassMiddleTemplates

/-! Unit augmentation and two units of energy force a single coefficient. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {f g : R}

theorem aug_sum (f : R) : mom 0 f=∑ i ∈ f.coeff.support, f.coeff i := by
  change Finsupp.liftAddHom _ f.coeff=_
  rw [Finsupp.liftAddHom_apply,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i _
  exact show f.coeff i*i^0=f.coeff i by simp

theorem small_energy (e : mom 0 f=1) (c : (sq f).coeff 0 ≤ 2) : Translate f 1 := by
  have hc : f.coeff.support.card≤1 := by
    have := card_bound f
    by_contra! h
    obtain ⟨i,j,n,t⟩ := Finset.card_eq_two.mp (show f.coeff.support.card=2 by omega)
    rw [sq,EdgePlane.norm_constant,t,Finset.sum_pair n] at c
    rw [aug_sum,t,Finset.sum_pair n] at e
    have a : f.coeff i≠0 := Finsupp.mem_support_iff.mp (by simp [t])
    have b : f.coeff j≠0 := Finsupp.mem_support_iff.mp (by simp [t])
    rcases lt_or_gt_of_ne a with u|u
    · nlinarith
    have : f.coeff j < 0 := by omega
    nlinarith
  obtain ⟨i,rfl⟩ := single e hc
  exact ⟨-i,by rw [← T_add,neg_add_cancel,T_zero]⟩

theorem tri_expansion : sq tri = 1+1+1+T 1+T (-1)-T 2-T (-2)-T 3-T (-3) := by
  simp only [sq,tri,map_add,map_neg,map_one,invert_T,mul_add,add_mul,mul_neg,neg_mul,
    mul_one,one_mul,← T_add]
  norm_num
  ring

theorem tri_energy : (sq tri).coeff 0 = 3 := by
  have t (k : ℤ) : (T k:R).coeff 0=if k=0 then 1 else 0 := Finsupp.single_apply
  rw [tri_expansion]
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply,Finsupp.sub_apply,t,show (1:R).coeff 0=1 by simp]
  decide

theorem Translate.unit (e : Translate f 1) : sq f=1 := by
  obtain ⟨i,r⟩ := e
  rw [← sq_shift i f,r,sq,map_one,one_mul]

theorem divide_energy (e : mom 0 f=1) (r : mom 0 g=1) (t : sq f+sq g=1+sq tri) :
    (Translate f 1 ∧ sq g=sq tri) ∨ (sq f=sq tri ∧ Translate g 1) := by
  have w := congrArg (fun x : R => x.coeff 0) t
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,tri_energy,
    show (1:R).coeff 0=1 by simp] at w
  by_cases a : (sq f).coeff 0 ≤ 2
  · have u := small_energy e a
    rw [u.unit,add_right_inj] at t
    exact .inl ⟨u,t⟩
  have u := small_energy r (by omega)
  rw [u.unit,add_comm,add_right_inj] at t
  exact .inr ⟨t,u⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
