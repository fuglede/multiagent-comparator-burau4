import Proofs.CompassDepthRead

/-! A one-pass sufficient test for uniqueness against all strictly rising walks at the specified end. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

structure Record where
  counter : Counter
  plus : ℕ
  minus : ℕ
  deriving DecidableEq, Repr

def Record.push (r : Record) (d : Bool) (t : Counter) : Record :=
  if d then ⟨t,r.plus,r.minus+1⟩ else ⟨t,r.plus+1,r.minus⟩

def Record.pass (r : Record) := decide (r.plus≤1 ∨ r.minus≤1 ∨ r.counter.matched≤4)

def inspectWalk (b : Bool) : Parity.Letter → Walk → Option Record
  | p, [] => some ((Record.mk ⟨0,0⟩ 0 0).push p.2 ⟨0,0⟩)
  | p, q::w => do
    let r ← inspectWalk b q w
    let k := Parity.orient b (disp p q)
    let d := changeDir p q
    let z := r.push p.2 (r.counter.advance d k)
    if r.counter.allows d k && z.pass then some z else none

def passes (b : Bool) : Walk → Bool
  | [] => true
  | p::w => (inspectWalk b p w).isSome

def Record.sound (r : Record) (b : Bool) (p : Parity.Letter) (w : Walk) :=
  compute b p w=some r.counter ∧ r.plus=Excess.minority true (p::w) ∧
  r.minus=Excess.minority false (p::w) ∧ protectedWalk b (p::w)

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {r : Record}

theorem Record.counter_push (r : Record) (d : Bool) (t : Counter) :
    (r.push d t).counter=t := by cases d <;> rfl

theorem Record.extend (a : r.sound b q w) (p : Parity.Letter) :
    let k := Parity.orient b (disp p q)
    let d := changeDir p q
    let z := r.push p.2 (r.counter.advance d k)
    r.counter.allows d k=true → z.pass=true → z.sound b p (q::w) := by
  intro k d z l g
  obtain ⟨h,i,j,u⟩ := a
  have f : compute b p (q::w)=some z.counter := by
    simp [compute,h,z,Record.counter_push,show r.counter.allows (changeDir p q)
      (Parity.orient b (disp p q))=true from l,k,d]
  have cnt : z.plus=Excess.minority true (p::q::w) ∧ z.minus=Excess.minority false (p::q::w) := by
    cases t : p.2 <;> simp [z,Record.push,t,i,j,Excess.minority]
  obtain ⟨t,s⟩ := result f
  refine ⟨f,cnt.1,cnt.2,s,?_⟩
  rintro (_|⟨o,m⟩) x v e
  · cases e
    rcases of_decide_eq_true g with g|g|g
    · exact .inl ⟨true,cnt.1 ▸ g⟩
    · exact .inl ⟨false,cnt.2 ▸ g⟩
    exact .inr ⟨_,_,t,by omega⟩
  exact u.2 m x v (List.cons.inj e).2



theorem inspect_sound (g : inspectWalk b q w=some r) : r.sound b q w := by
  induction w generalizing q r with
  | nil =>
    simp only [inspectWalk,Option.some.injEq] at g
    subst r
    refine ⟨by rw [Record.counter_push]; rfl,?_,?_,
      sparse.protect ⟨q.2,by simp [Excess.minority]⟩ (power_unit b q 0)⟩ <;>
      cases t : q.2 <;> simp [Record.push,t,Excess.minority]
  | cons p w ih =>
    rw [inspectWalk] at g
    cases l : inspectWalk b p w with
    | none => simp [l] at g
    | some z =>
      simp [l] at g
      obtain ⟨⟨u,h⟩,rfl⟩ := g
      exact Record.extend (ih l) q u h

theorem passes_sound (g : passes b w=true) : protectedWalk b w := by
  cases w with
  | nil => exact sparse.protect ⟨true,by simp [Excess.minority]⟩ (power_unit b (0,false) 0).tail
  | cons q w =>
    obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp g
    exact (inspect_sound h).2.2.2

theorem unique (g : passes b v=true) (a : succeeds b w=true)
    (e : output (Y v)=output (Y w)) : v=w := (passes_sound g).unique a e

open NormalizedReflectionFrame Flank

theorem no_cut (h : Kernel (v++w)) (g : passes b v=true)
    (a : succeeds b (reverseSigns w)=true) : False := by
  have e := unique g a (cut_output h)
  apply h.1
  rw [Y_append,e,Y_reverse,inv_mul_cancel]
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
