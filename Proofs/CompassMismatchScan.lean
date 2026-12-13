import Proofs.CompassMismatchWeight

/-! A sufficient one-pass test combining the number of matches with the first unmatched coefficient. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

open DepthScan

structure Entry where
  data : DepthScan.Record
  coeff : ℤ
  deriving DecidableEq, Repr

def Entry.update (r : Entry) (b : Bool) (p q : Parity.Letter) : Entry :=
  let d := changeDir p q
  let k := Parity.orient b (disp p q)
  ⟨r.data.push p.2 (r.data.counter.advance d k), weight r.data.counter r.coeff d k⟩

def Entry.pass (r : Entry) : Bool := r.data.pass || r.coeff != 1

def read (b : Bool) : Parity.Letter → Walk → Option Entry
  | p, [] => some ⟨(DepthScan.Record.mk ⟨0,0⟩ 0 0).push p.2 ⟨0,0⟩,1⟩
  | p, q::w => do
    let r ← read b q w
    let z := r.update b p q
    if r.data.counter.allows (changeDir p q) (Parity.orient b (disp p q)) && z.pass
    then some z else none

def check (b : Bool) : Walk → Bool
  | [] => true
  | p::w => (read b p w).isSome

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {r : Entry}

structure Valid (b : Bool) (q : Parity.Letter) (w : Walk) (r : Entry) : Prop where
  compute : DepthScan.compute b q w=some r.data.counter
  plus : r.data.plus=Excess.minority true (q::w)
  minus : r.data.minus=Excess.minority false (q::w)
  coeff : marked r.data.counter r.coeff (Parity.side b (point q w)) (height b (q::w))

theorem Valid.first (p : Parity.Letter) (b : Bool) :
    Valid b p [] ⟨(DepthScan.Record.mk ⟨0,0⟩ 0 0).push p.2 ⟨0,0⟩,1⟩ := by
  have t := at_start b p
  have z : (Parity.side b (point p [])).y=0 := by
    rw [point_start]; cases b <;> simp [Parity.side,Col.dual,Col.step,Gate.origin]
  constructor
  · simp [DepthScan.Record.counter_push,DepthScan.compute]
  · cases h : p.2 <;> simp [DepthScan.Record.push,h,Excess.minority]
  · cases h : p.2 <;> simp [DepthScan.Record.push,h,Excess.minority]
  simp only [marked,DepthScan.Record.counter_push,z,mul_zero,zero_add,sub_zero]
  exact UnitRise.Shape.c t

theorem Valid.advance (a : Valid b q w r) (p : Parity.Letter)
    (l : r.data.counter.allows (changeDir p q) (Parity.orient b (disp p q))=true) :
    Valid b p (q::w) (r.update b p q) := by
  obtain ⟨g,i,j,e⟩ := a
  have f := (DepthScan.result g).1
  constructor
  · simp [DepthScan.compute,g,l,Entry.update,DepthScan.Record.counter_push]
  · cases z : p.2 <;> simp [Entry.update,DepthScan.Record.push,i,z,Excess.minority]
  · cases z : p.2 <;> simp [Entry.update,DepthScan.Record.push,j,z,Excess.minority]
  simp only [Entry.update,DepthScan.Record.counter_push]
  rw [point_move,side_move,(f.move p).1.mp l]
  cases d : changeDir p q <;> rw [d] at l
  · exact straight_mark f e l
  exact switch_mark f e l

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
