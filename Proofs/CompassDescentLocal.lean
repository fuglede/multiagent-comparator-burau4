import Proofs.CompassDescentHeight

/-! A nondecreasing last entry characterizes matching leading coefficients at that cut. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

open NormalizedReflectionFrame

def holds (p : Parity.Letter) (w : Walk) := ∀ b, height b w ≤ height b (p::w)

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}

theorem point_height (b : Bool) (p : Parity.Letter) (w : Walk) :
    Col.Peak (Parity.side b (point p w)).c (height b (p::w)) := by
  rw [← c_point]; exact measured _ _

theorem hold_iff :
    height b w ≤ height b (p::w) ↔
      ∃ h a, Face (Parity.side b (point p w)) h a := by
  have t := point_height b p w
  constructor
  · intro l
    refine ⟨_,_,held_face t ?_⟩
    rw [previous_observed]
    exact (measured _ _).cap.mono l
  rintro ⟨h,a,f⟩
  have u := face_back f
  rw [previous_observed] at u
  rw [t.unique (f.c.peak f.ne)]
  exact (measured _ _).le u

theorem holds.paired (a : holds p w) : Balance.Paired (point p w) := by
  obtain ⟨_,_,f⟩ := hold_iff.mp (a false)
  obtain ⟨_,_,g⟩ := hold_iff.mp (a true)
  exact (point_orbit p w).pair f g

theorem same_sign_level (a : height b v ≤ height b (p::v))
    (d : height b w ≤ height b (q::w)) (s : p.2=q.2)
    (e : output (Y (p::v))=output (Y (q::w))) : p=q := by
  obtain ⟨_,_,f⟩ := hold_iff.mp a
  obtain ⟨_,_,g⟩ := hold_iff.mp d
  unfold point at f g
  rw [s] at f
  exact Prod.ext (identify_level (same_level f) (same_level g) e) s

theorem head_eq (a : holds p v) (d : holds q w)
    (e : output (Y (p::v))=output (Y (q::w))) : p=q := by
  have f := a.paired
  have g := d.paired
  unfold point at f g
  obtain ⟨r,t⟩ := identify f g e
  apply Prod.ext r
  cases h : p.2 <;> cases k : q.2 <;> simp [h,k,sign] at t ⊢

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
