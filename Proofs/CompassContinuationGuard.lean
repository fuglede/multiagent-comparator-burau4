import Proofs.CompassContinuationRival

/-! A test at one end against every strictly rising rival, with no restrictions on its step sizes. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

variable {b : Bool} {v w : Walk} {p q r : Parity.Letter}

def shallow (b : Bool) (q : Parity.Letter) (w : Walk) :=
  ∃ s j, LocalShape b q w s j ∧ height b (q::w)-3 ≤ j

theorem shallow.head (g : shallow b q w) (a : succeeds b (q::w)=true)
    (c : succeeds b (p::v)=true) (e : output (Y (q::w))=output (Y (p::v))) : q=p := by
  by_contra n
  cases v with
  | nil => exact alternative_length a c e n rfl
  | cons r v =>
    obtain ⟨red,d,f⟩ := two_steps a c e n
    obtain ⟨s,j,t,l⟩ := g
    have u : (Parity.opposite p).2=q.2 := by
      by_contra z
      exact d.not_ge (switch_rise (FreeGroup.isReduced_cons_cons.mp red).2 z (rises a).le).le
    have m := ((t.classify red (rises a) d).mp f).four
    have := (t.positive u d).peak.le m
    omega

def guarded (b : Bool) (w : Walk) :=
  succeeds b w=true ∧ ∀ u p v, w=u++p::v →
    saved b p v=some (topPair b (p::v)) → cheap b (p::v) ∨ shallow b p v

theorem guarded.tail (g : guarded b (p::v)) : guarded b v :=
  ⟨succeeds_tail g.1,fun u q w e => g.2 (p::u) q w (congrArg (p :: ·) e)⟩

theorem guarded.head (g : guarded b (p::v)) (a : succeeds b (q::w)=true)
    (e : output (Y (p::v))=output (Y (q::w))) : p=q := by
  by_contra n
  rcases g.2 [] p v rfl (alternative g.1 (rises a) e n) with t|t
  · exact n ((t.clear g.1).head a e)
  exact n (t.head g.1 a e)

theorem guarded.unique (g : guarded b v) (a : succeeds b w=true)
    (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons q w => exact ((above_empty a).ne (same_height e _)).elim
  | cons p v ih =>
    cases w with
    | nil => exact ((above_empty g.1).ne (same_height e.symm _)).elim
    | cons q w =>
      have t := g.head a e
      subst q
      obtain ⟨i,d⟩ := p
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih g.tail (succeeds_tail a) (output_cancel _ e))

open NormalizedReflectionFrame Flank

theorem guarded.no_cut (h : Kernel (v++w)) (g : guarded b v)
    (a : succeeds b (reverseSigns w)=true) : False := by
  have e := g.unique a (cut_output h)
  apply h.1
  rw [Y_append,e,Y_reverse,inv_mul_cancel]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
