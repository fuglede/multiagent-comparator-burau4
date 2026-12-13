import Proofs.CompassFlankShort

/-! Three remaining outside letters occupy one of two adjacent pairs of levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def twin (i j r : ℤ) := (i= -2 ∧ j= -2 ∧ r= -3) ∨ (i=3 ∧ j=3 ∧ r=4)

theorem twin_forced {i j r : ℤ} {d : Bool} (a : Pole.Near i) (b : Pole.Near j) (c : Pole.Far r)
    (h : (Pole.digit i (sign d)+Pole.digit j (sign d)+Pole.digit r (-sign d))%6=0) :
    twin i j r := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;>
    cases d <;> first | (unfold twin; decide) | exact absurd h (by decide)

theorem three_labels {w : Walk} {i j r : ℤ} {d e f : Bool}
    (h : out w=[(i,d),(j,e),(r,f)]) (a : accepts (vec (Y w))) :
    twin i j r ∨ twin i r j ∨ twin j r i := by
  obtain ⟨p,t⟩ := three_out h a
  rcases p with ⟨u,v,s,k,l⟩|⟨u,v,s,k,l⟩|⟨u,v,s,k,l⟩
  · rw [k,l,← add_assoc] at t
    exact .inl (twin_forced u v s t)
  · rw [k,l,add_comm (Pole.digit j _),← add_assoc] at t
    exact .inr (.inl (twin_forced u s v t))
  · rw [← k] at l
    rw [l,add_comm] at t
    apply Or.inr; apply Or.inr; apply twin_forced (d:=e) v s u
    rwa [show -sign e=sign d by omega]

theorem four_out {w : Walk} (h : Outer w) (a : accepts (vec (Y w)))
    (e : ∃ p ∈ out w, Nearest p.1) : 4 ≤ (out w).length := by
  generalize hw : out w = l at e ⊢
  rcases l with _|⟨⟨i,d⟩,l⟩
  · exact (h.off hw).elim
  rcases l with _|⟨⟨j,b⟩,l⟩
  · exact (one_out hw a).elim
  rcases l with _|⟨⟨r,c⟩,l⟩
  · obtain ⟨u,v⟩ := two_out h.reduced hw a
    simp [u,v] at e
  rcases l with _|⟨s,l⟩
  · have t := three_labels hw a
    simp [Nearest] at e
    unfold twin at t
    omega
  · simp

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
