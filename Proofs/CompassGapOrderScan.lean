import Proofs.CompassGapOrderReset

/-! A six-integer scan retaining the degree gap through repeated pairs and arbitrary large increases. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise
noncomputable section

def allowed (b : Bool) (p q : Parity.Letter) (t r : Leading.Track) : Bool :=
  decide (r.c.a≠0 ∧ (r.c.a≠ -r.y.a ∨
    Parity.orient b (disp p q)= -1 ∧ changeDir p q=true ∨
    r.c.h=t.c.h+1 ∧ (changeDir p q=false ∨ r.repeats=false)))

def scan (b : Bool) : Parity.Letter → Walk → Option Leading.Track
  | _, [] => some (Leading.first b)
  | p, q::w =>
    match scan b q w with
    | none => none
    | some t =>
      let r := t.next b p q
      if allowed b p q t r then some r else none

def check (b : Bool) : Walk → Bool
  | [] => true
  | p::w => (scan b p w).isSome

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {t : Leading.Track}

theorem advance (x : Leading.accurate b q w t) (u : succeeds b (q::w)=true)
    (a : Gap (Parity.side b (point q w))) (ok : allowed b p q t (t.next b p q)=true) :
    Leading.accurate b p (q::w) (t.next b p q) ∧ succeeds b (p::q::w)=true ∧
      Gap (Parity.side b (point p (q::w))) := by
  obtain ⟨n,k⟩ := of_decide_eq_true ok
  have f := (x.moves p).2 n
  have g := extend_rise u ((x.moves p).1.mp n)
  refine ⟨f,g,?_⟩
  rcases k with z|⟨j,d⟩|⟨l,e⟩
  · exact reset f z
  · rw [point_move,side_move,j,d]; exact a.switch
  have h : height b (p::q::w) = height b (q::w)+1 := by rw [x.height_eq,f.height_eq,l]
  cases d : changeDir p q
  · have c := point_height b p (q::w)
    rw [h] at c
    rw [point_move,side_move,d] at c ⊢
    exact a.straight (exposed (rises u).le).1 c
  apply safe_switch g d h
  intro j
  have l := (f.repeated g).mpr j
  simp [d,l] at e



theorem scan_sound (a : scan b p v=some t) :
    Leading.accurate b p v t ∧ succeeds b (p::v)=true ∧ Gap (Parity.side b (point p v)) := by
  induction v generalizing p t with
  | nil =>
    simp [scan] at a
    subst t
    rw [Leading.accurate,point_start]
    have h := ordered_gap (UnitRise.single b p)
    rw [point_start] at h
    exact ⟨first_valid b,rfl,h⟩
  | cons q v ih =>
    cases h : scan b q v with
    | none => simp [scan,h] at a
    | some r =>
      obtain ⟨x,u,l⟩ := ih h
      rw [scan,h] at a
      simp only at a
      split at a
      next z =>
        obtain rfl := Option.some.inj a
        exact advance x u l z
      contradiction

theorem check_tail (a : check b (p::v)=true) : check b v=true := by
  cases v with
  | nil => rfl
  | cons q v =>
    cases h : scan b q v
    · simp [check,scan,h] at a
    simp [check,h]
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
