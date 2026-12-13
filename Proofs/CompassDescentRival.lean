import Proofs.CompassDescentClosed

/-! Read a competing head from a single column by adjoining its inverse. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk}

theorem output_prepend (a : output (Y v)=output (Y w)) (r : Parity.Letter) :
    output (Y (r::v))=output (Y (r::w)) := by
  obtain ⟨i,d⟩ := r
  rw [Y_cons,Y_cons]
  exact output_mul a _

theorem same_height (e : output (Y v)=output (Y w)) (b : Bool) : height b v=height b w := by
  rw [height,observed,height,observed,e]

theorem rival_height (e : output (Y v)=output (Y (r::w))) (b : Bool) :
    height b (Parity.opposite r::v)=height b w := by
  have t := output_prepend e (Parity.opposite r)
  rw [back] at t
  exact same_height t b

theorem rival_reduced (d : FreeGroup.IsReduced (p::v)) (n : p≠r) :
    FreeGroup.IsReduced (Parity.opposite r::p::v) := by
  refine FreeGroup.isReduced_cons_cons.mpr ⟨fun h => ?_,d⟩
  have m : p.2≠r.2 := fun s => n (Prod.ext h.symm s)
  change (!r.2)=p.2
  cases a : r.2 <;> cases c : p.2 <;> simp [a,c] at m ⊢

theorem rival_held (d : FreeGroup.IsReduced (p::q::v)) (u : holds q v)
    (l : height b (p::q::v)<height b (q::v)) (a : holds r w)
    (e : output (Y (p::q::v))=output (Y (r::w))) :
    triple b p q v := by
  have n : p≠r := by
    rintro rfl
    have t := a b
    rw [← rival_height e,back_height,← same_height e] at t
    omega
  have h : Bridge (Parity.opposite r) p q v :=
    ⟨rival_reduced d n,u,fun i => by rw [rival_height e,same_height e]; exact a i⟩
  exact h.third l



theorem rival_rise (d : FreeGroup.IsReduced (p::q::v)) (u : holds q v)
    (l : height b (p::q::v)<height b (q::v)) (a : height (!b) w<height (!b) (r::w))
    (e : output (Y (p::q::v))=output (Y (r::w))) (n : p≠r) :
    still b q v := by
  have t := (rebound_iff (rival_reduced d n) u l).mp
    (by rw [rival_height e,same_height e]; exact a)
  exact t.2.2

theorem rival_change (d : FreeGroup.IsReduced (p::q::v)) (u : holds q v)
    (l : height b (p::q::v)<height b (q::v)) (a : height b w<height b (r::w))
    (e : output (Y (p::q::v))=output (Y (r::w))) (n : p≠r) :
    choices b (Parity.opposite r) p q v := by
  apply second_loss (rival_reduced d n) u l
  intro g
  have t := g b
  rw [rival_height e,same_height e] at t
  exact a.not_ge t
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
