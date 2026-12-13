import Proofs.CompassExcessPowers

/-! Sums with positive leading coefficients retain the larger of their two degrees. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess
noncomputable section

def PosAt (x : R) (h : ℤ) := ∃ a : ℤ, Mark x h a ∧ 0<a

variable {f g : R} {h i j a : ℤ}

theorem smaller (u : Mark f h a) (v : Col.Cap g i) (l : i<h) :
    Mark (f+g) h a := by
  have t : Mark g i _ := ⟨v,rfl⟩
  simpa only [add_zero] using u.add (t.pad l)

theorem PosAt.peak (u : PosAt f h) : Col.Peak f h := by
  obtain ⟨a,p,t⟩ := u
  exact p.peak t.ne'

theorem PosAt.shift (u : PosAt f h) (k : ℤ) : PosAt (T k*f) (k+h) := by
  obtain ⟨a,p,t⟩ := u
  exact ⟨_,p.shift k,t⟩

theorem PosAt.plus (u : PosAt f h) (v : Col.Cap g i) (l : i<h) : PosAt (f+g) h := by
  obtain ⟨a,p,t⟩ := u
  exact ⟨_,smaller p v l,t⟩

theorem PosAt.add (u : PosAt f h) (v : PosAt g i) : PosAt (f+g) (max h i) := by
  rcases lt_trichotomy i h with l|rfl|l
  · rw [max_eq_left l.le]; exact u.plus v.peak.cap l
  · obtain ⟨a,p,t⟩ := u
    obtain ⟨d,q,r⟩ := v
    rw [max_self]
    exact ⟨_,p.add q,by omega⟩
  rw [max_eq_right l.le,add_comm]
  exact v.plus u.peak.cap l

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
