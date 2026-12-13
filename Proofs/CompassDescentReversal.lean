import Proofs.CompassDescentNarrow

/-! The old coordinate is recoverable from the two refreshed ones. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

def previous (v : Col) := C' 0*v.x + P*v.c

theorem undo (v : Col) : previous (Col.step v)=v.c :=
  congrArg Prod.snd (mirror_twice v.pair)

theorem previous_eq (v : Col) :
    previous v = C' 0 * (v.x+v.c) + T (-1)*v.c := by
  simp only [previous,C',P,Sides.S,neg_zero,T_zero,mul_one]
  ring

variable {v : Col} {h a : ℤ}

theorem coeff_ne {f : R} (e : Col.Peak f h) : f.coeff h ≠ 0 := by
  intro u
  have t : Mark f h 0 := ⟨e.cap,u⟩
  obtain ⟨_,j⟩ := jet t
  have := e.le j.drop.cap
  omega

theorem cap_sum (t : Face v h a) : Col.Cap (v.x + v.c) (h-1) := by
  have u := t.x.add t.c
  rw [neg_add_cancel] at u
  obtain ⟨_,j⟩ := jet u
  exact j.drop.cap

theorem face_back (t : Face v h a) : Col.Cap (previous v) h := by
  rw [previous_eq]
  have c : Col.Cap (C' 0) 1 := ends_reflection.2.2.1.hi.le
  exact (c.mul (cap_sum t)).add (t.c.cap.shift (-1)) (by omega) (by omega)

theorem previous_cap (a : Col.Peak v.c h) (e : Col.Cap (previous v) h) :
    Col.Cap (v.x+v.c) (h-1) := by
  by_cases z : v.x+v.c=0
  · rw [z]; exact cap_zero _
  obtain ⟨i,j,t,_⟩ := finite_ends z
  have c : Col.Peak (C' 0) 1 := ends_reflection.2.2.1.hi
  have p := c.mul (show Col.Peak (v.x+v.c) i from t.hi)
  have q : C' 0*(v.x+v.c)=previous v + -(T (-1)*v.c) := by rw [previous_eq]; ring
  rw [q] at p
  have := p.le (e.add (a.cap.shift (-1)).neg le_rfl (by omega))
  exact (show Col.Peak (v.x+v.c) i from t.hi).cap.mono (by omega)

theorem held_face (a : Col.Peak v.c h) (e : Col.Cap (previous v) h) :
    Face v h (v.c.coeff h) := by
  have t := previous_cap a e
  have m : Mark (v.x+v.c) (h-1) _ := ⟨t,rfl⟩
  have n : Mark (-v.c) h (-(v.c.coeff h)) := ⟨a.cap.neg,by simp⟩
  refine ⟨?_,⟨a.cap,rfl⟩,coeff_ne a⟩
  simpa only [zero_add,add_neg_cancel_right] using (m.pad (by omega : h-1<h)).add n

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
