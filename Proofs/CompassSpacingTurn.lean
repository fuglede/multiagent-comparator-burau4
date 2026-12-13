import Proofs.CompassSpacingSpace

/-! A unit negative displacement at a sign change transports both triples unchanged. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {v : Col} {h i j k s m n a r : ℤ}

theorem order_lift {x y : R} (e : Jet x j 1 n) (l : Col.Cap y (j-2)) :
    Jet (T 1*x+y) (j+1) 1 n ∧ (T 1*x+y).coeff (j+1-2)=x.coeff (j-2) := by
  constructor
  · rw [add_comm j 1]
    simpa only [add_zero] using (e.shift 1).add (under (l.mono (by omega)))
  have g : Mark y (j-2) _ := ⟨l,rfl⟩
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,shift_coeff,g.above _ (by omega),
    add_zero,show j+1-2-1=j-2 by omega]

theorem Order.turn (d : Order v h s j m n a r) :
    Order (Col.step (pivot true (-1) v)) (h+1) s (j+1) m n 0 0 := by
  let z := pivot true (-1) v
  have y : (Col.step z).y=T 1*v.y := by change T (- -1)*v.y=_; rw [neg_neg]
  have u : UnitRise.defect z=v.x+v.c := by
    change T 1*(T (-1)*v.x)+v.c=v.x+v.c
    rw [← mul_assoc,Col.unit_T,one_mul]
  have f : Col.Cap (UnitRise.defect z) (j-2) := by rw [u]; exact d.x.mark.cap
  have l := d.le
  have c : (Col.step z).c=T 1*v.c+UnitRise.delta z := update_c z
  have g : residueAt (Col.step z) s=T 1*residueAt v s+UnitRise.delta z := by
    rw [residueAt,y,c,mul_left_comm (T s),residueAt,mul_add,add_assoc]
  have a1 := order_lift d.c ((delta_cap f).mono (by omega))
  have a2 := order_lift d.err (delta_cap f)
  refine ⟨by rw [c]; exact a1.1,by rw [g]; exact a2.1,?_,by omega,.inl rfl,d.compare,
    ?_,by omega,?_⟩
  · rw [neg_zero]
    exact under ((active_cap f).mono (by omega))
  · intro e l
    rw [g,c,a1.2,a2.2]
    exact d.strict e (by omega)
  intro e
  rw [y,(d.first (by omega)).1,mul_zero]
  exact ⟨rfl,rfl,le_rfl⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
