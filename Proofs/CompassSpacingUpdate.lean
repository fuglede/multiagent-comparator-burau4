import Proofs.CompassSpacingOrder

/-! Coefficient formulas for the observation and the inactive error after a same-sign move. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {v : Col} {h i j k s m n a r : ℤ}

theorem delta_jet (f : Jet (UnitRise.defect v) j 1 n) :
    Jet (UnitRise.delta v) j 1 (n+1) := by
  simpa only [UnitRise.delta,add_zero] using f.add (Balance.pad (f.mark.shift (-1)) (by omega))

theorem delta_third (f : Jet (UnitRise.defect v) j 1 n) :
    (UnitRise.delta v).coeff (j-2)=(UnitRise.defect v).coeff (j-2)+n := by
  rw [UnitRise.delta,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,shift_coeff,
    show j-2- -1=j-1 by omega,f.next]

theorem new_active (f : Jet (UnitRise.defect v) j 1 n) :
    Jet ((Col.step v).x+(Col.step v).c) (j-2) (-1) (-n) := by
  rw [update_x,show j-2= -2+j by omega]
  exact ReturnPath.negative (f.shift (-2))

theorem new_lead (c : Jet v.c h 1 m) (f : Jet (UnitRise.defect v) j 1 n) (l : j≤h) :
    Jet (Col.step v).c (h+1) 1 (m+(if j=h then 1 else 0)) := by
  rw [update_c,add_comm h 1]
  split
  next e =>
    simpa only [add_zero] using (c.shift 1).add (Balance.pad (delta_jet f).mark (by omega))
  next e =>
    simpa only [add_zero] using (c.shift 1).add
      (under ((delta_jet f).mark.cap.mono (by omega)))

theorem new_third (f : Jet (UnitRise.defect v) j 1 n) (l : j≤h) :
    (Col.step v).c.coeff (h+1-2)=v.c.coeff (h-2)+
      (if j=h then n+1 else if j+1=h then 1 else 0) := by
  rw [update_c,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,shift_coeff,
    show h+1-2-1=h-2 by omega]
  congr 1
  split
  next e => rw [show h+1-2=j-1 by omega,(delta_jet f).next]
  split
  next e => rw [show h+1-2=j by omega,(delta_jet f).mark.coeff]
  next e => exact (delta_jet f).mark.above _ (by omega)

theorem passive_formula (v : Col) (k : ℤ) :
    residueAt (Col.step (pivot false k v)) (1+k)=
      UnitRise.delta (pivot false k v)+T 1*(v.x+v.c) := by
  rw [residueAt,step_passive,show (pivot false k v).x=T (-k)*v.x from rfl,← mul_assoc,← T_add,
    add_neg_cancel,T_zero,one_mul,show (pivot false k v).c=v.c from rfl,add_comm]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
