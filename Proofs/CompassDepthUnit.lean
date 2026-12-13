import Proofs.CompassDepthAdvance

/-! Exact unit test without Laurent arithmetic, retaining the number of cancelled terms. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

def compute (b : Bool) : Parity.Letter → Walk → Option Counter
  | _, [] => some ⟨0,0⟩
  | p, q::w => do
    let t ← compute b q w
    let k := Parity.orient b (disp p q)
    if t.allows (changeDir p q) k then some (t.advance (changeDir p q) k) else none

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {t : Counter}

def correct (b : Bool) (q : Parity.Letter) (w : Walk) (t : Counter) :=
  t.fits (Parity.side b (point q w)) (height b (q::w))

theorem at_start (b : Bool) (p : Parity.Letter) : correct b p [] ⟨0,0⟩ := by
  obtain ⟨s,j,t⟩ := UnitRise.single b p
  have z : (Parity.side b (point p [])).y=0 := by
    rw [point_start]; cases b <;> simp [Parity.side,Col.dual,Col.step,Gate.origin]
  have e := (inactive t).mp z
  subst j
  simp only [correct,Counter.fits,sub_zero]
  refine ⟨t.c,.inl z,?_,t.behind⟩
  rw [z,mul_zero,zero_add]; exact ⟨1,t.c,by decide⟩

theorem correct.move (a : correct b q w t) (p : Parity.Letter) :
    let k := Parity.orient b (disp p q)
    let d := changeDir p q
    (t.allows d k=true ↔ height b (p::q::w)=height b (q::w)+1) ∧
    (t.allows d k=true → correct b p (q::w) (t.advance d k)) := by
  intro k d
  have h := point_height b p (q::w)
  rw [point_move,side_move] at h
  have f (g : t.allows d k=true) :
      (t.advance d k).fits (Col.step (pivot d k (Parity.side b (point q w)))) (height b (q::w)+1) := by
    unfold correct at a
    revert g; cases d with
    | false => intro g; exact a.straight_step g
    | true => intro g; exact a.switched_step g
  have r (g : t.allows d k=true) := h.unique ((UnitRise.Shape.c (f g)).peak (by decide))
  refine ⟨⟨r,fun l => ?_⟩,fun g => ?_⟩
  · rw [l] at h
    exact Counter.fits.necessary a h
  rw [correct,point_move,side_move,r g]
  exact f g

theorem uniform_cons : uniform b (p::w) ↔
    uniform b w ∧ height b (p::w)=height b w+1 := by
  refine ⟨fun a => ⟨a.tail,a [] p w rfl⟩,?_⟩
  rintro ⟨a,h⟩ (_|⟨q,u⟩) i v e
  · cases e; exact h
  exact a u i v (List.cons.inj e).2

theorem result (g : compute b q w=some t) : correct b q w t ∧ uniform b (q::w) := by
  induction w generalizing q t with
  | nil =>
    simp [compute] at g
    subst t
    exact ⟨at_start _ _,power_unit b q 0⟩
  | cons p w ih =>
    rw [compute] at g
    cases l : compute b p w with
    | none => simp [l] at g
    | some z =>
      obtain ⟨m,a⟩ := ih l
      simp [l] at g
      obtain ⟨u,rfl⟩ := g
      exact ⟨(m.move q).2 u,uniform_cons.mpr ⟨a,(m.move q).1.mp u⟩⟩

theorem complete (a : uniform b (q::w)) : ∃ t, compute b q w=some t := by
  induction w generalizing q with
  | nil => exact ⟨_,rfl⟩
  | cons p w ih =>
    obtain ⟨t,h⟩ := ih a.tail
    have e := ((result h).1.move q).1.mpr (a [] q _ rfl)
    simp [compute,h,e]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
