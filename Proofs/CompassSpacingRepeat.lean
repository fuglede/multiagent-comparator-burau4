import Proofs.CompassSpacingUpdate

/-! Keeping the same alignment preserves the strict comparison at the third coefficient. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {v : Col} {h i j k s m n a r : ℤ}

theorem Order.carry (d : Order v h s j m n a r)
    (e : UnitRise.defect (pivot false k v)=residueAt v s) :
    Order (Col.step (pivot false k v)) (h+1) (1+k) j
      (m+(if j=h then 1 else 0)) (n+1-a) 1 n := by
  let z := pivot false k v
  have f : Jet (UnitRise.defect z) j 1 n := by rw [e]; exact d.err
  have l := d.le
  have t := d.tag
  have u := d.compare
  have o : j=h → a=0 := fun g => (d.first g).2.1
  refine ⟨new_lead (v:=z) d.c f l,?_,new_active f,by omega,.inr rfl,?_,?_,?_,by omega⟩
  · rw [passive_formula,sub_eq_add_neg]
    simpa only [add_zero] using (delta_jet f).add (Balance.pad (d.x.mark.shift 1) (by omega))
  · split <;> omega
  · intro y _
    have c := new_third f l
    have x : (residueAt (Col.step z) (1+k)).coeff (j-2) =
        (residueAt v s).coeff (j-2)+n + -r := by
      rw [passive_formula,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
        delta_third f,shift_coeff,d.x.next,e]
    rw [x,c,show z.c=v.c from rfl]
    by_cases g : j=h
    · have h1 := (d.first g).2.2
      have h2 := (d.absent g).2
      rw [ite_eq_left g]; omega
    rw [ite_eq_right g] at y ⊢
    have a1 : a=1 := by omega
    have eq : m=n := by omega
    have a2 := d.strict eq (by omega)
    have a3 := d.aux eq a1
    split_ifs at * <;> omega
  intro y _
  split_ifs at * <;> omega

theorem Order.again (d : Order v h s j m n a r)
    (l : 1+k=s ∨ j=h) :
    Safe (Col.step (pivot false k v)) (h+1) (1+k) := by
  have e : UnitRise.defect (pivot false k v)=residueAt v s := by
    change T 1*(T k*v.y)+v.c=T s*v.y+v.c
    rw [← mul_assoc,← T_add]
    rcases l with m|m
    · rw [m]
    rw [(d.first m).1,mul_zero,mul_zero]
  exact ⟨_,_,_,_,_,d.carry e⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
