import Proofs.CompassLeadingAlign

/-! Propagate the two highest coefficients on just one end, up to loss of strict growth. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

structure Track where
  c : Two
  y : Two
  deriving DecidableEq, Repr

def Track.x (t : Track) := Two.mk t.c.h (-t.c.a) (-t.c.m)

def Track.valid (t : Track) (v : Col) :=
  Double v t.c.h t.c.a t.c.m ∧ t.c.a≠0 ∧ t.y.reads v.y

def Track.update (t : Track) (d : Bool) (k : ℤ) :=
  Track.mk (t.c.combine ((if d then t.x else t.y).move k))
    ((if d then t.y else t.x).move (-k))

variable {t : Track} {v : Col} {b : Bool}

theorem Track.valid.c (u : t.valid v) : t.c.reads v.c := by
  rw [Two.reads,ite_eq_right u.2.1]; exact u.1.c

theorem Track.valid.x (u : t.valid v) : t.x.reads v.x := by
  rw [Two.reads,ite_eq_right (show t.x.a≠0 from neg_ne_zero.mpr u.2.1)]; exact u.1.x

theorem Track.compute (u : t.valid v) (d : Bool) (k : ℤ) :
    let r := t.update d k
    let w := Col.step (pivot d k v)
    Double w r.c.h r.c.a r.c.m ∧ r.y.reads w.y := by
  cases d
  · exact ⟨Two.combine_sound (v:=pivot false k v) u.c (u.2.2.move k),u.x.move (-k)⟩
  exact ⟨Two.combine_sound (v:=pivot true k v) u.c (u.x.move k),u.2.2.move (-k)⟩

def first (b : Bool) := Track.mk ⟨if b then 2 else 1,1,1⟩ ⟨0,0,0⟩

theorem first_valid (b : Bool) : (first b).valid (Parity.side b (Col.step Gate.origin)) := by
  cases b
  · have c : Jet Gate.origin.c 0 1 0 := by
      simpa [Gate.origin] using Jet.of_top (top_T 0)
    exact ⟨Balance.lagging (v:=Gate.origin) (cap_zero _) c,by decide,rfl⟩
  have c : Jet Gate.origin.dual.c 1 1 0 := by
    simpa [Gate.origin,Col.dual] using Jet.of_top (top_T 1)
  simp only [Parity.side,ite_true,dual_step]
  exact ⟨Balance.lagging (v:=Gate.origin.dual)
    (by simp [Gate.origin,Col.dual]; exact cap_zero _) c,by decide,
    by simp [Two.reads,first,Gate.origin,Col.dual,Col.step]⟩



theorem Two.cancelled (c y : Two) (a : (c.combine y).a=0) :
    (c.combine y).h=c.h+1 := by
  by_cases t : y.a=0
  · simp [combine,t]
  by_cases l : y.h ≤ c.h
  · simp [combine,t,max_eq_left l]
  have e : c.h≠y.h := by omega
  simp [combine,t,max_eq_right (by omega : c.h ≤ y.h),atHeight,e] at a
  split_ifs at a <;> simp_all
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
