import Proofs.CompassGateAlternations

/-! The leading two coefficients at a specified bound, including a zero first coefficient. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

structure Jet (f : R) (h a b : ℤ) : Prop where
  mark : Mark f h a
  next : f.coeff (h-1)=b

variable {f g : R} {h i a b c d : ℤ}

theorem jet (t : Mark f h a) : ∃ b, Jet f h a b := ⟨_,t,rfl⟩

theorem Jet.of_top (t : Top f h a b) : Jet f h a (a*b) := ⟨Mark.of_top t,t.second⟩

theorem Jet.add (u : Jet f h a b) (v : Jet g h c d) : Jet (f+g) h (a+c) (b+d) :=
  ⟨u.mark.add v.mark,by simp [u.next,v.next]⟩

theorem Jet.mul (u : Jet f h a b) (v : Jet g i c d) :
    Jet (f*g) (h+i) (a*c) (a*d+b*c) := by
  refine ⟨u.mark.mul v.mark,?_⟩
  rw [coeff_mul_top u.mark.above v.mark.above _ (by omega),show h+i-1-h=i-1 by omega,
    show h+i-1-(h-1)=i by omega,u.mark.coeff,v.mark.coeff,u.next,v.next]

theorem Jet.shift (u : Jet f h a b) (k : ℤ) : Jet (T k*f) (k+h) a b := by
  simpa only [one_mul,mul_zero,zero_mul,add_zero] using (Jet.of_top (top_T k)).mul u

theorem under (t : Col.Cap f (h-2)) : Jet f h 0 0 := by
  have e : Mark f (h-2) (f.coeff (h-2)) := ⟨t,rfl⟩
  exact ⟨e.pad (by omega),e.above _ (by omega)⟩

theorem pad (t : Mark f i a) (e : i=h-1) : Jet f h 0 a := by
  subst i
  exact ⟨t.pad (by omega),t.coeff⟩

theorem Jet.drop (t : Jet f h 0 b) : Mark f (h-1) b := by
  refine ⟨?_,t.next⟩
  rw [Col.Cap,ReflectionSupport.degree_eq]
  apply Finset.sup_le
  intro i hi
  apply WithBot.coe_le_coe.mpr
  by_contra! h'
  apply Finsupp.mem_support_iff.mp hi
  by_cases e : i=h
  · rw [e,t.mark.coeff]
  exact t.mark.above _ (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
