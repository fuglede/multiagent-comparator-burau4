import Proofs.CompassSpacingMemory

/-! One pass over the signs and levels proves the order at every suffix. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

def scan (b : Bool) : Parity.Letter → Walk → Option (Option ℤ)
  | _, [] => some none
  | p, q::w => (scan b q w).bind fun i => next i (changeDir p q) (Parity.orient b (disp p q))

def accepts (b : Bool) : Walk → Bool
  | [] => true
  | p::w => (scan b p w).isSome

variable {h k : ℤ} {v : Col} {x y : Option ℤ} {d : Bool}

theorem remembers.advance (f : remembers v h x) (g : next x d k=some y) :
    remembers (Col.step (pivot d k v)) (h+1) y := by
  cases d
  · cases x with
    | none =>
      simp [next] at g
      subst y
      exact f.1.straight (.inl f.2)
    | some i =>
      simp [next] at g
      obtain ⟨l,rfl⟩ := g
      exact Safe.straight f (.inr (by omega))
  simp [next] at g
  obtain ⟨rfl,rfl⟩ := g
  cases x with
  | some i => exact Safe.switch f
  | none =>
    refine ⟨f.1.switch,?_⟩
    change T (- -1)*v.y=0
    rw [f.2,mul_zero]

theorem remembers.safe (f : remembers v h x) : ∃ s, Safe v h s := by
  cases x with
  | none => exact ⟨0,f.1⟩
  | some i => exact ⟨1+i,f⟩

theorem remembers.peak (f : remembers v h x) : Col.Peak v.c h := by
  obtain ⟨_,_,_,_,_,_,a⟩ := f.safe
  exact a.c.mark.peak (by decide)

variable {b : Bool} {w : Walk} {p q : Parity.Letter}

theorem valid (g : scan b p w=some x) :
    remembers (Parity.side b (point p w)) (height b (p::w)) x ∧ uniform b (p::w) := by
  induction w generalizing p x with
  | nil =>
    simp [scan] at g
    subst x
    exact ⟨start _ _,power_unit b p 0⟩
  | cons q w ih =>
    rw [scan] at g
    cases t : scan b q w with
    | none => simp [t] at g
    | some z =>
      rw [t] at g
      have l : next z (changeDir p q) (Parity.orient b (disp p q))=some x := g
      obtain ⟨r,a⟩ := ih t
      have u := r.advance l
      have c := point_height b p (q::w)
      rw [point_move,side_move] at c
      have e := c.unique u.peak
      refine ⟨?_,DepthScan.uniform_cons.mpr ⟨a,e⟩⟩
      rw [point_move,side_move,e]
      exact u

theorem tail (g : accepts b (p::w)=true) : accepts b w=true := by
  cases w with
  | nil => rfl
  | cons q w =>
    cases t : scan b q w with
    | none => simp [accepts,scan,t] at g
    | some z => simp [accepts,t]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
