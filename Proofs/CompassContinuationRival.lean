import Proofs.CompassContinuationClassify

/-! A genuinely competing word must supply two consecutive decreases, one for each of its first two letters. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

variable {b : Bool} {v w : Walk} {p q r : Parity.Letter}

theorem alternative_length (a : succeeds b (q::w)=true) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) (n : q≠p) : v≠[] := by
  rintro rfl
  have t := length_le a
  rw [Excess.gain,same_height e,first_rise,List.length_cons] at t
  have z : w.length=0 := by omega
  have h := List.length_eq_zero_iff.mp z
  subst w
  apply n
  apply same_sign_level (rises a).le (rises c).le _ e
  have s := charge_eq e
  rw [charge_step,charge_step] at s
  cases i : q.2 <;> cases j : p.2 <;> simp [sign,i,j] at s ⊢

theorem two_steps (a : succeeds b (q::w)=true) (c : succeeds b (p::r::v)=true)
    (e : output (Y (q::w))=output (Y (p::r::v))) (n : q≠p) :
    let i := Parity.opposite p
    let j := Parity.opposite r
    FreeGroup.IsReduced (j::i::q::w) ∧
      height b (i::q::w)<height b (q::w) ∧
      height b (j::i::q::w)<height b (i::q::w) := by
  have g := output_prepend e (Parity.opposite p)
  rw [Descent.back] at g
  refine ⟨FreeGroup.isReduced_cons_cons.mpr ⟨fun f => ?_,
    rival_reduced (succeeds_reduced a) n⟩,?_,?_⟩
  · have z := (FreeGroup.isReduced_cons_cons.mp (succeeds_reduced c)).1
      (show p.1=r.1 from f.symm)
    exact congrArg Bool.not z.symm
  · rw [rival_height e,same_height e]; exact rises c
  rw [rival_height g,same_height g]; exact rises (succeeds_tail c)



variable {s j : ℤ}

def LocalShape (b : Bool) (q : Parity.Letter) (w : Walk) (s j : ℤ) :=
  UnitRise.Shape (Parity.side b (point q w)) (height b (q::w)) s j

theorem LocalShape.positive (t : LocalShape b q w s j) (u : p.2=q.2)
    (d : height b (p::q::w)<height b (q::w)) : PosAt (errorAt b p q w) j := by
  have x := (Descent.delayed d.le).1
  rw [straight_input u] at x
  unfold LocalShape at t
  have f := t.lead
  rw [t.align x,← c_point] at f
  rw [errorAt,straight_input u]
  exact f

theorem LocalShape.classify (t : LocalShape b q w s j) (red : FreeGroup.IsReduced (r::p::q::w))
    (a : height b w<height b (q::w)) (d : height b (p::q::w)<height b (q::w)) :
    height b (r::p::q::w)<height b (p::q::w) ↔ options b r p q w := by
  have u : p.2=q.2 := by
    by_contra n
    exact d.not_ge (switch_rise (FreeGroup.isReduced_cons_cons.mp red).2 n a.le).le
  have c : PosAt (observed b (q::w)) (height b (q::w)) := by
    rw [c_point]; exact ⟨1,UnitRise.Shape.c t,by decide⟩
  have f := t.positive u d
  exact second_iff red a d (no_opposite c f) (no_opposite c f)

theorem rival_options (a : uniform b (q::w)) (c : succeeds b (p::r::v)=true)
    (e : output (Y (q::w))=output (Y (p::r::v))) (n : q≠p) :
    options b (Parity.opposite r) (Parity.opposite p) q w := by
  obtain ⟨red,d,f⟩ := two_steps (uniform_iff.mp a).1 c e n
  obtain ⟨s,j,t⟩ := a.ordered
  exact (LocalShape.classify t red a.higher d).mp f
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
