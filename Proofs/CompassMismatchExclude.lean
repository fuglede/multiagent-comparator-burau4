import Proofs.CompassMismatchAdvance

/-! The mismatch rules out every strictly rising explanation of the remaining column. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t : ℤ}

theorem Control.exclude (u : Control b p q w k h j a t)
    (red : FreeGroup.IsReduced (p::q::w)) (d : height b (p::q::w)<height b (q::w))
    (c : succeeds b v=true) : output (Y (p::q::w))≠output (Y v) := by
  intro e
  induction v generalizing p q w k h j t with
  | nil => exact u.no_end d e
  | cons r v ih =>
    have f : height b (Parity.opposite r::p::q::w)<height b (p::q::w) := by
      rw [rival_height e,same_height e]; exact rises c
    have n : p≠r := by
      rintro rfl
      rw [back_height] at f
      exact d.not_ge f.le
    have z := rival_reduced red n
    have g := output_prepend e (Parity.opposite r)
    rw [Descent.back] at g
    by_cases s : (Parity.opposite r).2=p.2
    · exact ih (u.same d s f) z f (succeeds_tail c) g
    exact ih (u.turn z d s f) z f (succeeds_tail c) g

theorem coincidence (u : succeeds b (q::w)=true) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) (n : q≠p)
    (x : Mark (observed b (q::w)) h a) (y : Mark (errorAt b (Parity.opposite p) q w) j t)
    (l : Col.Cap (leadX b q w+observed b (q::w)) (j+1)) (na : a≠0) (nt : t≠0) :
    t=a ∨ t= -a := by
  by_contra! m
  have d : height b (Parity.opposite p::q::w)<height b (q::w) := by
    rw [rival_height e,same_height e]; exact rises c
  have z := rival_reduced (succeeds_reduced u) n
  have s : (Parity.opposite p).2=q.2 := by
    by_contra f
    exact d.not_ge (switch_rise z f (rises u).le).le
  have g := output_prepend e (Parity.opposite p)
  rw [Descent.back] at g
  let i := Parity.orient b (disp (Parity.opposite p) q)
  have f : Control b (Parity.opposite p) q w i h j a t := by
    refine ⟨x,y,?_,na,nt,m.1,m.2⟩
    rw [incoming,show changeDir (Parity.opposite p) q=false by simp [changeDir,s,Crest.flip]]
    change Col.Cap (T i*(T (-i)*leadX b q w)+_) _
    rw [← mul_assoc,← T_add,add_neg_cancel,T_zero,one_mul]
    exact l
  exact f.exclude z d (succeeds_tail c) g



theorem must_be_one (u : succeeds b (q::w)=true) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) (n : q≠p)
    (f : LocalShape b q w k j)
    (g : Mark (T k*(Parity.side b (point q w)).y+observed b (q::w)) j t) : t=1 := by
  have d : height b (Parity.opposite p::q::w)<height b (q::w) := by
    rw [rival_height e,same_height e]; exact rises c
  have s : (Parity.opposite p).2=q.2 := by
    by_contra v
    exact d.not_ge (switch_rise (rival_reduced (succeeds_reduced u) n) v (rises u).le).le
  have z := (Descent.delayed d.le).1
  rw [straight_input s] at z
  unfold LocalShape at f
  have v : Mark (errorAt b (Parity.opposite p) q w) j t := by
    rw [errorAt,straight_input s,← f.align z]; exact g
  have x : Mark (observed b (q::w)) (height b (q::w)) 1 := by rw [c_point]; exact f.c
  have l : Col.Cap (leadX b q w+observed b (q::w)) (j+1) := by
    rw [c_point]; exact f.behind.mono (by omega)
  obtain ⟨a,m,h⟩ := f.lead
  rw [c_point] at g
  have := g.coeff.symm.trans m.coeff
  have := coincidence u c e n x v l (by decide) (by omega)
  omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
