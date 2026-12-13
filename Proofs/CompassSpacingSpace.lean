import Proofs.CompassSpacingRepeat

/-! A decrease by at least two in the same-sign displacement resets the comparison. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {v : Col} {h i j k s m n a r : ℤ}

theorem Order.low (d : Order v h s j m n a r) (g : j<h) (l : 1+k≤s-2) :
    Jet (UnitRise.defect (pivot false k v)) h 1 m ∧
    (UnitRise.defect (pivot false k v)).coeff (h-2) ≤ v.c.coeff (h-2) := by
  have x := smaller (ReturnPath.negative d.c).mark d.err.mark.cap g
  rw [residueAt,add_comm,add_neg_cancel_right] at x
  have y := x.shift (1+k-s)
  rw [← mul_assoc,← T_add,sub_add_cancel] at y
  have y0 : (T (1+k)*v.y).coeff (h-2)≤0 := by
    rcases (show 1+k-s+h ≤ h-2 by omega).eq_or_lt with f|f
    · rw [← f,y.coeff]; decide
    rw [y.above _ f]
  change Jet (T 1*(T k*v.y)+v.c) _ _ _ ∧ (T 1*(T k*v.y)+v.c).coeff _ ≤ _
  rw [← mul_assoc,← T_add,add_comm]
  refine ⟨?_,?_⟩
  · simpa only [add_zero] using d.c.add (under (y.cap.mono (by omega)))
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]; omega

theorem Order.spaced (d : Order v h s j m n a r) (g : j<h) (l : 1+k≤s-2) :
    Order (Col.step (pivot false k v)) (h+1) (1+k) h (m+1) (m+1) 1 m := by
  let z := pivot false k v
  obtain ⟨f,x⟩ := d.low g l
  have u := new_lead (v:=z) d.c f le_rfl
  rw [ite_eq_left rfl] at u
  refine ⟨u,?_,new_active f,by omega,.inr rfl,le_rfl,?_,?_,by omega⟩
  · rw [passive_formula]
    simpa only [add_zero] using (delta_jet f).add (under ((d.x.mark.shift 1).cap.mono (by omega)))
  · intro _ _
    have c := new_third f le_rfl
    rw [ite_eq_left rfl] at c
    have t : (v.x+v.c).coeff (h-2-1)≤0 := by
      by_cases y : j+1=h
      · rw [show h-2-1=j-2 by omega,d.x.mark.coeff]
        have := d.tag; omega
      rw [d.x.mark.above _ (by omega)]
    rw [passive_formula,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,shift_coeff,delta_third f,c,
      show (pivot false k v).c=v.c from rfl]
    omega
  intro _ _
  rw [ite_eq_left rfl]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
