import Proofs.CompassContinuationRun

/-! A unit word needs at least two letters of each sign and five cancellations to admit a different first letter. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {s j : ℤ}

theorem shortage (a : uniform b (q::w)) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) (n : q≠p) (d : Bool) :
    Excess.minority d (p::v)<Excess.minority d (q::w) := by
  have t : (p::v).length < (q::w).length := by
    by_contra! h
    exact n (List.cons.inj (a.longest c e h)).1
  have u := count_exact d (q::w)
  rw [charge_eq e] at u
  have l := count_exact d (p::v)
  omega

theorem two_each (a : uniform b (q::w)) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) (n : q≠p) (d : Bool) :
    2≤Excess.minority d (q::w) := by
  obtain ⟨i,j,t⟩ := a.ordered
  have l := (must_switch t a.success c e n).2 d
  have g := shortage a c e n d
  omega

def sparse (w : Walk) := ∃ d, Excess.minority d w ≤ 1

theorem sparse.tail (t : sparse (q::w)) : sparse w := by
  obtain ⟨d,l⟩ := t
  refine ⟨d,?_⟩
  simp only [Excess.minority,List.filter_cons] at l ⊢
  split at l
  · rw [List.length_cons] at l; omega
  exact l

def protectedStep (b : Bool) (q : Parity.Letter) (w : Walk) :=
  sparse (q::w) ∨ ∃ s j, LocalShape b q w s j ∧ height b (q::w)-j ≤ 4

def protectedWalk (b : Bool) (w : Walk) :=
  uniform b w ∧ ∀ u q v, w=u++q::v → protectedStep b q v

theorem protectedWalk.tail (a : protectedWalk b (q::w)) : protectedWalk b w :=
  ⟨a.1.tail,fun u p v e => a.2 (q::u) p v (congrArg (q :: ·) e)⟩

theorem protectedWalk.head (a : protectedWalk b (q::w)) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) : q=p := by
  by_contra n
  rcases a.2 [] q w rfl with ⟨d,l⟩|⟨s,j,t,l⟩
  · have := two_each a.1 c e n d; omega
  have := (must_switch t a.1.success c e n).1; omega

theorem protectedWalk.unique (a : protectedWalk b v) (c : succeeds b w=true)
    (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons q w => exact ((above_empty c).ne (same_height e _)).elim
  | cons p v ih =>
    cases w with
    | nil => exact ((above_empty a.1.success).ne (same_height e.symm _)).elim
    | cons q w =>
      have t := a.head c e
      subst q
      obtain ⟨i,d⟩ := p
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih a.tail (succeeds_tail c) (output_cancel _ e))

theorem sparse.protect (t : sparse w) (a : uniform b w) : protectedWalk b w := by
  refine ⟨a,?_⟩
  rintro u p v rfl
  left
  clear a
  induction u with
  | nil => exact t
  | cons q u ih => exact ih t.tail

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
