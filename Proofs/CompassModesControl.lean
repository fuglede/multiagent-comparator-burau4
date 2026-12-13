import Proofs.CompassModesBasis

/-! The two comparisons needed at a gap congruent to one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {v : Col} {f g p h k i j a b : ℤ}
variable {x y : R}

def Strong (x : R) (i : ℤ) := ∃ j, Col.Peak x j ∧ i ≤ j

theorem Strong.mul (e : Strong x i) (q : Col.Peak y 0) : Strong (y*x) i := by
  obtain ⟨j,u,l⟩ := e
  exact ⟨_,q.mul u,by omega⟩

theorem Strong.err (e : Strong x i) (q : Col.Cap (y-x) j) (l : j < i) : Strong y i := by
  obtain ⟨k,u,t⟩ := e
  exact ⟨k,by simpa using u.after q (by omega),t⟩

theorem Strong.neg (e : Strong x i) : Strong (-x) i := by
  obtain ⟨j,u,l⟩ := e
  exact ⟨_,u.neg,l⟩

theorem Strong.cancel (e : Strong (y*x) i) (q : Col.Peak y h) (l : h+j=i) :
    Strong x j := by
  obtain ⟨k,u,t⟩ := e
  exact ⟨k-h,peak_cancel q u (by omega),by omega⟩

def Sep (v : Col) (p f : ℤ) :=
  Strong (T (f-p)*Col.plus v + Col.flat v) (f-2) ∧
  Strong (T (f-p)*Col.plus v - spread*Col.flat v) (f-2)

structure Frame (v : Col) (p f a b : ℤ) : Prop where
  up : Mark (Col.plus v) p a
  eq : Mark (Col.flat v) f b
  low : Col.Cap (Col.minus v) (f-3)
  ua : a≠0
  eb : b≠0

def Legal (v : Col) (p f a b : ℤ) :=
  ((p-f)%4=0 ∧ 0<a*b) ∨ ((p-f)%4=2 ∧ a*b<0) ∨ ((p-f)%4=1 ∧ Sep v p f)

theorem Frame.reg (e : Frame v p f a b) (l : 3≤p-f) : Col.Regular v (p-1) := by
  apply recover_regular
  · rw [sub_add_cancel]; exact e.up.peak e.ua
  · exact e.eq.cap.mono (by omega)
  exact e.low.mono (by omega)

theorem negate (m : Mark x i a) : Mark (-x) i (-a) :=
  ⟨m.cap.neg,by rw [← m.coeff]; simp⟩

theorem mark_cancel (m : Mark (denom*x) i a) : Mark x i a := by
  have t := cap_cancel denom_peak m.cap (j:=i) (by omega)
  have d : Mark denom 0 1 := by
    have s := smaller mark_one (peak_T (-1)).cap.neg (by decide)
    rw [denom,pow_two,sub_eq_add_neg]
    exact s.mul s
  have n : Mark x i _ := ⟨t,rfl⟩
  have u := (d.mul n).coeff
  rw [zero_add,one_mul,m.coeff] at u
  exact ⟨t,u.symm⟩

theorem Frame.vf (e : Frame v p f a b) : Mark (spread*Col.flat v) f b := by
  simpa only [zero_add,one_mul] using spread_mark.mul e.eq

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
