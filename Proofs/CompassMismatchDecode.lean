import Proofs.CompassMismatchScan

/-! A successful coefficient scan excludes every strictly rising rival at the chosen end. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {r : Entry}

theorem checked (g : read b q w=some r) : Valid b q w r ∧ r.pass=true ∧ check b w=true := by
  induction w generalizing q r with
  | nil =>
    simp [read] at g
    subst r
    refine ⟨Valid.first _ _,?_,rfl⟩
    cases t : q.2 <;> simp [Entry.pass,DepthScan.Record.pass,DepthScan.Record.push]
  | cons p w ih =>
    rw [read] at g
    cases l : read b p w with
    | none => simp [l] at g
    | some z =>
      simp [l] at g
      obtain ⟨⟨u,h⟩,rfl⟩ := g
      exact ⟨(ih l).1.advance q u,h,by simp [check,l]⟩

theorem Valid.head (f : Valid b q w r) (g : r.pass=true) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) : q=p := by
  by_contra n
  obtain ⟨u,a⟩ := DepthScan.result f.compute
  have z : r.coeff=1 := by
    refine must_be_one a.success c e n u ?_
    rw [c_point]; exact f.coeff
  have l := DepthScan.competitor f.compute c e n
  have x := l.2.2 true
  have y := l.2.2 false
  have t := l.2.1
  rw [Continuation.initial,ite_eq_left rfl] at t
  simp [Entry.pass,DepthScan.Record.pass,z,f.plus,f.minus] at g
  omega

theorem unique (g : check b v=true) (c : succeeds b w=true)
    (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons q w => exact ((above_empty c).ne (same_height e _)).elim
  | cons p v ih =>
    obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp g
    obtain ⟨f,t,l⟩ := checked h
    cases w with
    | nil =>
      have a := (DepthScan.result f.compute).2.success
      exact ((above_empty a).ne (same_height e.symm _)).elim
    | cons q w =>
      have m := f.head t c e
      subst q
      obtain ⟨i,d⟩ := p
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih l (succeeds_tail c) (output_cancel _ e))

open NormalizedReflectionFrame Flank

theorem no_cut (h : Kernel (v++w)) (g : check b v=true)
    (a : succeeds b (reverseSigns w)=true) : False := by
  have e := unique g a (cut_output h)
  apply h.1
  rw [Y_append,e,Y_reverse,inv_mul_cancel]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
