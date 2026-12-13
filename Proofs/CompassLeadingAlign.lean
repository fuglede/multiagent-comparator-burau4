import Proofs.CompassLeadingConverse

/-! Align two leading pairs at a common height using integer arithmetic only. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

structure Two where
  h : ℤ
  a : ℤ
  m : ℤ
  deriving DecidableEq, Repr

def Two.move (t : Two) (k : ℤ) := Two.mk (k+t.h) t.a t.m
def Two.reads (t : Two) (x : R) := if t.a=0 then x=0 else Jet x t.h t.a t.m

def Two.atHeight (t : Two) (i : ℤ) : ℤ × ℤ :=
  if t.a=0 then (0,0) else
  if t.h=i then (t.a,t.m) else
  if t.h=i-1 then (0,t.a) else (0,0)

variable {t : Two} {x : R} {i : ℤ}

theorem Two.reads.move (a : t.reads x) (k : ℤ) : (t.move k).reads (T k*x) := by
  change if t.a=0 then T k*x=0 else Jet (T k*x) (k+t.h) t.a t.m
  unfold Two.reads at a
  split at a
  next h => simp [h,a]
  next h => rw [ite_eq_right h]; exact a.shift k

theorem Two.align (u : t.reads x) (l : t.a≠0 → t.h ≤ i) :
    Jet x i (t.atHeight i).1 (t.atHeight i).2 := by
  unfold reads at u
  unfold atHeight
  split
  next g =>
    rw [ite_eq_left g] at u
    rw [u]; exact under (cap_zero _)
  next g =>
    rw [ite_eq_right g] at u
    split
    next e => subst i; exact u
    next e =>
      split
      next h => exact pad u.mark h
      next h => exact under (u.mark.cap.mono (by have := l g; omega))



def Two.combine (c y : Two) :=
  let h := if y.a=0 then c.h else max c.h y.h
  let f := c.atHeight h
  let g := y.atHeight h
  Two.mk (h+1) (g.1+f.1) (g.2+g.1+(f.2+f.1))

variable {c y : Two} {v : Col}

theorem Two.combine_sound (u : c.reads v.c) (z : y.reads v.y) :
    Double (Col.step v) (c.combine y).h (c.combine y).a (c.combine y).m := by
  let h := if y.a=0 then c.h else max c.h y.h
  have f := Two.align (i:=h) u (by unfold h; split <;> omega)
  have g := Two.align (i:=h) z (by unfold h; split <;> omega)
  exact Balance.refresh g f

theorem Two.combine_height (c y : Two) : c.h < (c.combine y).h := by
  simp only [Two.combine]
  split <;> omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
