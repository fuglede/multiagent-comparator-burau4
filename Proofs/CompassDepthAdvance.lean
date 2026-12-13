import Proofs.CompassDepthCounter

/-! The counter copies, increments or resets the number of cancelled coefficients exactly. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

variable {t : Counter} {h i j k s : ℤ} {v : Col}

theorem straight (a : UnitRise.Shape v h s j)
    (f : PosAt (UnitRise.defect (pivot false k v)) i) (u : j ≤ i) (l : i ≤ h) :
    UnitRise.Shape (Col.step (pivot false k v)) (h+1) (1+k) i := by
  have z : 1+(0+k)=1+k := by omega
  rw [← z]
  refine ⟨step_mark (v:=pivot false k v) a.c (f.peak.cap.mono l),
    a.active.move k,?_,active_cap f.peak.cap⟩
  rw [step_passive,show (pivot false k v).x=T (-k)*v.x from rfl,shift_back,
    T_zero,one_mul,show (pivot false k v).c=v.c from rfl,add_comm]
  exact (delta_pos f).plus (a.behind.shift 1) (by omega)

theorem Counter.fits.straight_step (a : t.fits v h) (g : t.allows false k=true) :
    (t.advance false k).fits (Col.step (pivot false k v)) (h+1) := by
  simp only [Counter.fits,Counter.advance,Bool.false_eq_true,↓reduceIte] at a ⊢
  simp [Counter.allows] at g
  split
  next e =>
    rw [show h+1-(t.matched+1)=h-t.matched by omega]
    refine straight a ?_ le_rfl a.le
    change PosAt (T 1*(T k*v.y)+v.c) _
    rw [← mul_assoc,← T_add,e]
    exact a.lead
  next e =>
    rw [add_sub_cancel_right]
    refine straight a ?_ a.le le_rfl
    exact low_term (k:=k) (y:=v.y) a.y a.c (by rw [inactive a]; omega)

theorem Counter.fits.switched_step (a : t.fits v h) (g : t.allows true k=true) :
    (t.advance true k).fits (Col.step (pivot true k v)) (h+1) := by
  simp only [Counter.fits,Counter.advance,↓reduceIte] at a ⊢
  simp [Counter.allows] at g
  let z := pivot true k v
  have e : T (1+(t.shift+k))*(Col.step z).y + (Col.step z).c =
      T 1*(T t.shift*v.y+v.c) + UnitRise.delta z := by
    rw [step_passive,show z.x=T (-k)*v.y from rfl,shift_back,show z.c=v.c from rfl]
  split
  next l =>
    have u : Col.Cap (UnitRise.defect z) (h-t.matched-2) := by
      change Col.Cap (T 1*(T k*v.x)+v.c) _
      rw [l,← mul_assoc,Col.unit_T,one_mul]; exact a.behind
    have := a.le
    rw [show h+1-t.matched=1+(h-t.matched) by omega]
    refine ⟨step_mark (v:=z) a.c (u.mono (by omega)),
      a.y.move k,?_,(active_cap u).mono (by omega)⟩
    rw [e]; exact (a.lead.shift 1).plus (delta_cap u) (by omega)
  next l =>
    have f : PosAt (UnitRise.defect z) h :=
      low_term (k:=k) a.active a.c (.inr (by omega))
    rw [show h+1-min t.matched 1=max (1+(h-t.matched)) h by omega]
    refine ⟨step_mark (v:=z) a.c f.peak.cap,a.y.move k,?_,(active_cap f.peak.cap).mono (by omega)⟩
    rw [e]; exact (a.lead.shift 1).add (delta_pos f)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
