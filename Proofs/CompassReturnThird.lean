import Proofs.CompassReturnAlternating

/-! The coefficient two places below the leader is transported unchanged until the first exceptional switch. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t m n f : ℤ}

theorem shift_coeff (x : R) (k i : ℤ) : (T k*x).coeff i=x.coeff (i-k) := by
  rw [mul_comm]
  simp [T,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_mul_single_apply,sub_eq_add_neg]

theorem Data.third (u : Data b p q w k h j a t m n f) (z : 5≤h-j) :
    (observed b (p::q::w)).coeff (h-1-2)=(observed b (q::w)).coeff (h-2) := by
  have g := (times_C u.err).mark.above (h-1-2) (by omega)
  rw [errorAt] at g
  rw [refresh_c,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,g,zero_add,shift_coeff,
    show h-1-2- -1=h-2 by omega]

theorem Data.level (u : Data b p q w k h j a t m n f)
    (red : FreeGroup.IsReduced (r::p::q::w)) (s : r.2≠p.2)
    (l : height b (r::p::q::w)<height b (p::q::w)) (z : 4≤h-j) :
    Parity.orient b (disp r p)=1 := by
  have g := u.stable z
  have x := smaller (negative g).mark u.active.mark.cap (by omega)
  rw [add_comm,add_neg_cancel_right] at x
  have := (against red s l g.mark u.ne x (neg_ne_zero.mpr u.ne)).2
  omega

theorem Data.flip_third (u : Data b p q w k h j a t m n f)
    (red : FreeGroup.IsReduced (r::p::q::w)) (s : r.2≠p.2)
    (l : height b (r::p::q::w)<height b (p::q::w)) (z : 4≤h-j) :
    (errorAt b r p (q::w)).coeff (j+2-2)= -(errorAt b p q w).coeff (j-2) := by
  rw [errorAt,(switch_data red s b).2,u.level red s l z,new_error,add_sub_cancel_right]
  simp only [AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,shift_coeff]



theorem pivot_back (b : Bool) (p q : Parity.Letter) (w : Walk) :
    T (-1)*leadX b p (q::w)+observed b (p::q::w) =
      T (-1)*observed b (q::w)+T 1*errorAt b p q w-T (-2)*observed b (p::q::w) := by
  have v := congrArg (T (-2)* ·) (new_error b p q w)
  rw [mul_add,mul_neg,← mul_assoc,← mul_assoc,← T_add,← T_add,
      show (-2:ℤ)+1= -1 by decide,neg_add_cancel,T_zero,one_mul] at v
  have c := refresh_c b p q w
  simp only [C',neg_zero,T_zero,mul_one] at c
  rw [errorAt] at v ⊢
  linear_combination v + c

theorem Data.paired_two (u : Data b p q w k h j a t m n 0)
    (red : FreeGroup.IsReduced (r::p::q::w)) (d : height b (p::q::w)<height b (q::w))
    (l : height b (r::p::q::w)<height b (p::q::w)) (s : r.2≠p.2)
    (y : paired a m t n) (z : h-j=2) :
    t= -a ∧ (errorAt b p q w).coeff (j-2)= -(observed b (q::w)).coeff (h-2) := by
  have e := (u.two red d l z).1
  have neg := u.ne
  have i : n= -m := by unfold paired at y; omega
  have c := u.at_two z
  rw [show a+t=0 by omega,show m+(n+t)= -a by omega] at c
  have v := (against red s l c.drop (neg_ne_zero.mpr neg)
    (u.at_two_x z) (neg_ne_zero.mpr u.nz)).2
  have g := drop_iff.mp l
  rw [(switch_data red s b).2,show Parity.orient b (disp r p)= -1 by omega,
      (measured _ _).unique (c.drop.peak (neg_ne_zero.mpr neg)),pivot_back] at g
  have a1 : Mark _ (h-1-1-2) _ := ⟨g,rfl⟩
  have r1 := a1.above (h-3) (by omega)
  have f1 := c.drop.above (h-3- -2) (by omega)
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply,shift_coeff,f1,sub_zero,show h-3- -1=h-2 by omega,
    show h-3-1=j-2 by omega] at r1
  exact ⟨e,by rw [add_comm] at r1; exact eq_neg_of_add_eq_zero_left r1⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
