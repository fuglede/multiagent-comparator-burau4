import Proofs.CompassUnitInput

/-! The gap persists both when copying the active entry and when shifting the inactive one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess
noncomputable section

variable {v : Col} {h s j k : ℤ}

theorem shift_back (y : R) (k s : ℤ) :
    T (s+k)*(T (-k)*y)=T s*y := by
  rw [← mul_assoc,← T_add,add_neg_cancel_right]

theorem Shape.straight (a : Shape v h s j) (u : v.y=0 ∨ k<s) :
    Ordered (Col.step (pivot false k v)) (h+1) := by
  let z := pivot false k v
  obtain ⟨i,f,t,l⟩ : ∃ i, PosAt (defect z) i ∧ j ≤ i ∧ i ≤ h := by
    rcases a.y.defect (v:=z) a.c (k:=k) rfl u with g|g
    · exact ⟨h,g,a.le,le_rfl⟩
    exact ⟨j,by rw [g]; exact a.lead,le_rfl,a.le⟩
  refine ⟨1+(0+k),i,step_mark (v:=z) a.c (f.peak.cap.mono l),
    a.active.move k,?_,active_cap f.peak.cap⟩
  rw [step_passive,show (pivot false k v).x=T (-k)*v.x from rfl,shift_back,
    T_zero,one_mul,show (pivot false k v).c=v.c from rfl,add_comm]
  exact (delta_pos f).plus (a.behind.shift 1) (by omega)

theorem Shape.switched (a : Shape v h s j) (u : v.x=0 ∨ k<0) :
    Ordered (Col.step (pivot true k v)) (h+1) := by
  let z := pivot true k v
  have e : T (1+(s+k))*(Col.step z).y + (Col.step z).c =
      T 1*(T s*v.y+v.c) + delta z := by
    rw [step_passive,show z.x=T (-k)*v.y from rfl,shift_back,show z.c=v.c from rfl]
  rcases a.active.defect (v:=z) a.c (k:=k) rfl u with f|f
  · refine ⟨1+(s+k),max (1+j) h,step_mark (v:=z) a.c f.peak.cap,
      a.y.move k,?_,(active_cap f.peak.cap).mono (by omega)⟩
    rw [e]; exact (a.lead.shift 1).add (delta_pos f)
  have l : Col.Cap (defect z) (j-2) := by rw [f,T_zero,one_mul]; exact a.behind
  have t := a.le
  refine ⟨1+(s+k),1+j,step_mark (v:=z) a.c (l.mono (by omega)),
    a.y.move k,?_,(active_cap l).mono (by omega)⟩
  rw [e]; exact (a.lead.shift 1).plus (delta_cap l) (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
