import Proofs.CompassBalanceControl

/-! If the copied entry is low enough, the determinant restarts at a square. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

variable {v : Col} {h i a b c k : ℤ}

theorem reset (f : Double v h a c) (ha : a≠0) (t : Mark v.y (h-1) (-b))
    (p : 0 < a*(a-b)) : Control (Col.step v) := by
  have g : Double (Col.step v) (h+1) a (c+a-b) := by
    simpa only [zero_add,add_zero,show -b + (c+a) = c+a-b by ring] using
      refresh (v:=v) (pad (h:=h) t rfl) f.c
  exact from_odd (g.face ha) g.c f.x (by omega) (by omega) ha (by nlinarith)

theorem restart (f : Double v h a c) (ha : a≠0) (t : Col.Cap v.y (h-2)) :
    Control (Col.step v) := by
  apply reset (b:=0) f ha
  · rw [neg_zero]
    exact (show Mark v.y (h-2) _ from ⟨t,rfl⟩).pad (by omega)
  · rw [sub_zero]
    exact mul_self_pos.mpr ha

theorem Control.rise (r : Control v) (hk : 0 < k) :
    Control (Col.step (Col.step (pivot true k v))) := by
  obtain ⟨h,a,f,y⟩ := r.bound
  obtain ⟨c,x⟩ := jet (f.x.shift k)
  obtain ⟨b,t⟩ := jet (f.c.pad (by omega : h < k+h))
  have g := refresh (v:=pivot true k v) x t
  apply restart g (by simpa using f.ne)
  exact (y.shift (-k)).mono (by omega)

theorem first_double : Double (Col.step Col.seed) 1 1 1 := by
  have t : Jet (1:R) 0 1 0 := by simpa using Jet.of_top (top_T 0)
  simpa only [zero_add,add_zero] using ahead (v:=Col.seed) t (cap_zero _)

theorem initial_one : Control (Col.step Col.seed) :=
  ⟨_,_,first,.inl rfl⟩

theorem initial_two : Control (Col.step (Col.step Col.seed)) :=
  restart first_double (by decide) (cap_zero _)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
