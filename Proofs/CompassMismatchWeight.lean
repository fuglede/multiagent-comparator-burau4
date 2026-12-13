import Proofs.CompassMismatchExclude

/-! Track the leading coefficient of the unmatched part during unit growth. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

open DepthScan

def weight (t : Counter) (a : ℤ) (d : Bool) (k : ℤ) : ℤ :=
  if d then
    if k= -1 ∨ t.matched=0 then a else if t.matched=1 then a+1 else 1
  else if 1+k=t.shift then a else 1

def marked (t : Counter) (a : ℤ) (v : Col) (h : ℤ) :=
  Mark (T t.shift*v.y+v.c) (h-t.matched) a

variable {v : Col} {h s j k i a : ℤ} {t : Counter}

theorem delta_mark (f : Mark (UnitRise.defect v) i a) :
    Mark (UnitRise.delta v) i a := smaller f (f.shift (-1)).cap (by omega)

theorem low_mark {y : R} (e : aligned y h s) (c : Mark v.c h 1)
    (l : v.y=T k*y) (u : y=0 ∨ 1+k<s) : Mark (UnitRise.defect v) h 1 := by
  rw [UnitRise.defect,l,← mul_assoc,← T_add,add_comm]
  have g : Col.Cap (T (1+k)*y) (h-1) := by
    rcases u with rfl|u
    · rw [mul_zero]; exact cap_zero _
    have f := e.cap.shift (1+k-s)
    rw [← mul_assoc,← T_add,sub_add_cancel] at f
    exact f.mono (by omega)
  exact smaller c g (by omega)

theorem straight_mark (f : t.fits v h) (e : marked t a v h)
    (l : t.allows false k=true) :
    marked (t.advance false k) (weight t a false k) (Col.step (pivot false k v)) (h+1) := by
  unfold Counter.fits at f
  simp only [marked,weight,Counter.advance,Bool.false_eq_true,↓reduceIte]
  rw [step_passive,show (pivot false k v).x=T (-k)*v.x from rfl,← mul_assoc,← T_add,
    add_neg_cancel,T_zero,one_mul,show (pivot false k v).c=v.c from rfl,add_comm]
  split
  next u =>
    have g : Mark (UnitRise.defect (pivot false k v)) (h-t.matched) a := by
      change Mark (T 1*(T k*v.y)+v.c) _ _
      rw [← mul_assoc,← T_add,u]; exact e
    rw [show h+1-(t.matched+1)=h-t.matched by omega]
    exact smaller (delta_mark g) (f.behind.shift 1) (by omega)
  next u =>
    simp [Counter.allows] at l
    have g := low_mark (v:=pivot false k v) (k:=k) f.y f.c rfl (by rw [inactive f]; omega)
    rw [add_sub_cancel_right]
    exact smaller (delta_mark g) (f.behind.shift 1) (by have := f.le; omega)



theorem switch_mark (f : t.fits v h) (e : marked t a v h)
    (l : t.allows true k=true) :
    marked (t.advance true k) (weight t a true k) (Col.step (pivot true k v)) (h+1) := by
  unfold Counter.fits at f
  unfold marked at e
  simp only [marked,weight,Counter.advance,↓reduceIte]
  rw [step_passive,show (pivot true k v).x=T (-k)*v.y from rfl,shift_back,
    show (pivot true k v).c=v.c from rfl]
  have z := e.shift 1
  have t0 := f.le
  by_cases u : k= -1
  · have g : Col.Cap (UnitRise.defect (pivot true k v)) (h-t.matched-2) := by
      change Col.Cap (T 1*(T k*v.x)+v.c) _
      rw [u,← mul_assoc,Col.unit_T,one_mul]; exact f.behind
    rw [ite_eq_left u,ite_eq_left (Or.inl u),show h+1-t.matched=1+(h-t.matched) by omega]
    exact smaller z (delta_cap g) (by omega)
  simp [Counter.allows] at l
  have g := delta_mark (low_mark (v:=pivot true k v) (k:=k) f.active f.c rfl (.inr (by omega)))
  rw [ite_eq_right u]
  rcases lt_trichotomy t.matched 1 with q|q|q
  · rw [min_eq_left q.le,ite_eq_left (Or.inr (by omega)),
        show h+1-t.matched=1+(h-t.matched) by omega]
    exact smaller z g.cap (by omega)
  · rw [min_eq_right q.ge,ite_eq_right (by omega),ite_eq_left q,add_sub_cancel_right]
    rw [show 1+(h-t.matched)=h by omega] at z
    exact z.add g
  rw [min_eq_right q.le,ite_eq_right (by omega),ite_eq_right q.ne',add_sub_cancel_right,add_comm]
  exact smaller g z.cap (by omega)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
