import Proofs.CompassReturnDeep

/-! A forced prefix of sign choices and the first place the usual displacement can fail. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

def trace (p : Parity.Letter) : Walk → List Bool
  | [] => []
  | r::v => decide ((Parity.opposite r).2≠p.2)::trace (Parity.opposite r) v

inductive Route (a m : ℤ) : ℤ → ℤ → ℤ → ℤ → List Bool → Bool → Prop
  | two {n f : ℤ} {s : Bool}
      (l : m+n=a ∨ (s=true ∧ m+n=0) ∨ (s=false ∧ m+n=2*a)) :
      Route a m 2 (-a) n f [] s
  | three {n f : ℤ} (l : m+n=a ∨ m+n=2*a) :
      Route a m 3 (-a) n f [] true
  | same {d t n f : ℤ} {v : List Bool} {s : Bool}
      (g : Route a m (d-2) t (n+t+f) (-t) v s) :
      Route a m d t n f (false::v) s
  | turn {d t n f : ℤ} {v : List Bool} {s : Bool}
      (g : Route a m (d-3) (-t) (-n) 0 v s) :
      Route a m d t n f (true::v) s

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t m n f : ℤ}

theorem Data.shallow (u : Data b p q w k h j a t m n f)
    (red : FreeGroup.IsReduced (r::p::q::w)) (d : height b (p::q::w)<height b (q::w))
    (l : height b (r::p::q::w)<height b (p::q::w)) (z : h-j≤3) :
    Route a m (h-j) t n f [] (decide (r.2≠p.2)) := by
  have g := u.bound d
  by_cases e : h-j=3
  · obtain ⟨v,s,h⟩ := u.three red d l e
    rw [e,v,decide_eq_true s]
    exact .three h
  have y : h-j=2 := by omega
  have v := (u.two red d l y).1
  have c := u.at_two y
  rw [show a+t=0 by omega] at c
  rw [y,v]
  apply Route.two
  by_cases ng : m+(n+t)=0
  · exact .inl (by omega)
  right
  by_cases s : r.2=p.2
  · have := (u.like d s l c.drop ng).1
    exact .inr ⟨by simp [s],by omega⟩
  have := (against red s l c.drop ng (u.at_two_x y) (neg_ne_zero.mpr u.nz)).1
  exact .inl ⟨decide_eq_true s,by omega⟩



theorem Data.route (u : Data b p q w k h j a t m n f)
    (red : FreeGroup.IsReduced (p::q::w)) (d : height b (p::q::w)<height b (q::w))
    (c : succeeds b v=true) (e : output (Y (p::q::w))=output (Y v)) :
    ∃ (l : List Bool) (s : Bool) (rest : List Bool),
      trace p v=l++s::rest ∧ Route a m (h-j) t n f l s := by
  induction v generalizing p q w k h j t n f with
  | nil => exact (u.no_end d e).elim
  | cons r v ih =>
    have y : height b (Parity.opposite r::p::q::w)<height b (p::q::w) := by
      rw [rival_height e,same_height e]; exact rises c
    have z := rival_reduced red (show p≠r by
      rintro rfl; rw [back_height] at y; exact d.not_ge y.le)
    by_cases small : h-j≤3
    · exact ⟨[],_,_,rfl,u.shallow z d y small⟩
    have g := output_prepend e (Parity.opposite r)
    rw [Descent.back] at g
    by_cases s : (Parity.opposite r).2=p.2
    · obtain ⟨v',s',r',e',l⟩ := ih (u.same d s y (by omega)) z y (succeeds_tail c) g
      rw [show h-1-(j+1)=h-j-2 by omega] at l
      exact ⟨false::v',s',r',by simp [trace,e',s],.same l⟩
    obtain ⟨v',s',r',e',l⟩ := ih (u.turn z s y (by omega)) z y (succeeds_tail c) g
    rw [show h-1-(j+2)=h-j-3 by omega] at l
    exact ⟨true::v',s',r',by rw [trace,decide_eq_true s,e']; rfl,.turn l⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
