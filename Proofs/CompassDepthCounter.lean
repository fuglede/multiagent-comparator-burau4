import Proofs.CompassContinuationBudget

/-! Two integers suffice to detect a unit rise and measure the depth at the inactive entry. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

structure Counter where
  shift : ℤ
  matched : ℤ
  deriving DecidableEq, Repr

def Counter.fits (t : Counter) (v : Col) (h : ℤ) :=
  UnitRise.Shape v h t.shift (h-t.matched)

def Counter.allows (t : Counter) (d : Bool) (k : ℤ) : Bool :=
  if d then decide (k<0) else decide (t.matched=0 ∨ k<t.shift)

def Counter.advance (t : Counter) (d : Bool) (k : ℤ) : Counter :=
  if d then ⟨1+(t.shift+k),if k= -1 then t.matched else min t.matched 1⟩
  else ⟨1+k,if 1+k=t.shift then t.matched+1 else 1⟩

variable {t : Counter} {h s j k : ℤ} {v : Col}

theorem inactive (a : UnitRise.Shape v h s j) : v.y=0 ↔ h=j := by
  constructor
  · intro l
    have e := a.lead.peak
    rw [l,mul_zero,zero_add] at e
    exact (a.c.peak (by decide)).unique e
  intro l
  rcases a.y with z|g
  · exact z
  subst j
  obtain ⟨u,f,p⟩ := a.lead
  have := f.coeff.symm.trans (g.add a.c).coeff
  omega

theorem Counter.fits.necessary (a : t.fits v h) {d : Bool}
    (l : Col.Peak (Col.step (pivot d k v)).c (h+1)) :
    t.allows d k=true := by
  unfold Counter.fits at a
  cases d
  · have u := a.y.lower (v:=pivot false k v) a.c rfl l
    rw [inactive a] at u
    simp [Counter.allows]; omega
  have u := a.active.lower (v:=pivot true k v) a.c rfl l
  exact decide_eq_true (u.resolve_left (a.x.peak (by decide)).ne)

theorem low_term {x y : R} (e : aligned y h s) (c : Mark x h 1)
    (u : y=0 ∨ 1+k<s) : PosAt (T 1*(T k*y)+x) h := by
  rw [← mul_assoc,← T_add,add_comm]
  have g : Col.Cap (T (1+k)*y) (h-1) := by
    rcases u with rfl|u
    · rw [mul_zero]; exact cap_zero _
    have f := e.cap.shift (1+k-s)
    rw [← mul_assoc,← T_add,sub_add_cancel] at f
    exact f.mono (by omega)
  exact ⟨_,smaller c g (by omega),by decide⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
