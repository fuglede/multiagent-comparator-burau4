import Proofs.CompassParityMemory

/-! Two deterministic scans of adjacent differences, one for each end of the Laurent support. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

def state : List ℤ → State
  | [] | [_] => none
  | i::j::p => next (j-i) (state (j::p))

def Clear : List ℤ → Prop
  | [] | [_] => True
  | i::j::p => Clear (j::p) ∧ Safe (j-i) (state (j::p))

def Unblocked (p : List ℤ) := Clear p ∧ Clear (p.map Neg.neg)

variable {v : Col} {i j : ℤ} {p : List ℤ}

structure Ends (v : Col) (j : ℤ) (p : List ℤ) : Prop where
  paired : Balance.Paired v
  upper : ∃ h, Memory v h j (state (j::p))
  lower : ∃ l, Memory v.dual l (-j) (state ((j::p).map Neg.neg))

theorem Ends.start (i : ℤ) : Ends (Col.step Gate.origin) i [] := by
  obtain ⟨b,⟨h,a,f,_⟩,⟨l,c,g,_⟩⟩ := Profile.start 0 0
  refine ⟨b,⟨h,a,f,rfl⟩,⟨l,c,g,?_⟩⟩
  simp [state,Record,Col.dual,Col.step,Gate.origin]

theorem Unblocked.tail (a : Unblocked (i::j::p)) : Unblocked (j::p) :=
  ⟨a.1.1,a.2.1⟩

theorem Ends.advance (a : Ends v j p) (e : Unblocked (i::j::p)) :
    Ends (Col.step (pivot false (-(i+j)) v)) i (j::p) := by
  obtain ⟨_,⟨h,f⟩,⟨l,g⟩⟩ := a
  obtain ⟨b,r,m⟩ := f.advance (i:=i) e.1.2
  obtain ⟨c,s,n⟩ := g.advance (i:= -i) e.2.2
  have t := f.level.x.cap.shift (- -(i+j))
  have u := g.level.x.cap.shift (- -(-i + -j))
  rw [show -(-i + -j) = - -(i+j) by omega] at u n
  refine ⟨?_,⟨_,m⟩,by rw [dual_step,dual_pivot]; exact ⟨_,n⟩⟩
  unfold Balance.Paired
  rw [dual_step,dual_pivot]
  exact ⟨_,_,_,_,m.level,n.level,t,u,by omega⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
