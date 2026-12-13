import Proofs.CompassReturnThird

/-! If the two leading pairs are proportional by a sign, so are the leading triples. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t m n f : ℤ}

theorem Data.paired_third (u : Data b p q w k h j a t m n 0)
    (red : FreeGroup.IsReduced (p::q::w)) (d : height b (p::q::w)<height b (q::w))
    (c : succeeds b v=true) (e : output (Y (p::q::w))=output (Y v))
    (y : paired a m t n) :
    paired a ((observed b (q::w)).coeff (h-2)) t ((errorAt b p q w).coeff (j-2)) := by
  induction v generalizing p q w k h j t n with
  | nil => exact (u.no_end d e).elim
  | cons r v ih =>
    have l : height b (Parity.opposite r::p::q::w)<height b (p::q::w) := by
      rw [rival_height e,same_height e]; exact rises c
    have z := rival_reduced red (show p≠r by
      rintro rfl; rw [back_height] at l; exact d.not_ge l.le)
    obtain ⟨s,g⟩ := u.paired_step red d c e y
    rcases g with g|g
    · exact .inr (u.paired_two z d l s y g)
    have h' := output_prepend e (Parity.opposite r)
    rw [Descent.back] at h'
    have r' := ih (u.turn z s l (by omega)) z l (succeeds_tail c) h'
      (by unfold paired at y ⊢; omega)
    rw [u.third g,u.flip_third z s l (by omega)] at r'
    unfold paired at r' ⊢
    omega

theorem Data.equal (u : Data b p q w k h j 1 1 m m 0)
    (red : FreeGroup.IsReduced (p::q::w)) (d : height b (p::q::w)<height b (q::w))
    (c : succeeds b v=true) (e : output (Y (p::q::w))=output (Y v)) :
    (h-j)%6=5 ∧
    (errorAt b p q w).coeff (j-2)=(observed b (q::w)).coeff (h-2) ∧
    ∃ (l : ℕ) (rest : List Bool), h-j=3*l+2 ∧ trace p v=List.replicate l true++true::rest := by
  obtain ⟨l,s,r',g,z⟩ := u.route red d c e
  obtain ⟨x,o,i,w'⟩ := z.equal
  have t := u.paired_third red d c e (.inl ⟨rfl,rfl⟩)
  refine ⟨w',?_,l.length,r',i,?_⟩
  · unfold paired at t; omega
  rw [g,← x,o]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
