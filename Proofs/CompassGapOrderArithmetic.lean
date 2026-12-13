import Proofs.CompassGapOrderDecode

/-! The integer updates on a run of unit gains and on the first larger jump. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise
noncomputable section

def steady (t : Leading.Track) :=
  t.c.a=1 ∧ (t.y.a=0 ∨ t.y.a= -1 ∧ 0 ≤ t.c.m+t.y.m)

variable {c y : Leading.Two} {t : Leading.Track} {k : ℤ}

theorem low_case (f : c.a=1) (g : y.a=0 ∨ y.a= -1) (l : y.a=0 ∨ y.h<c.h) :
    (c.combine y).h=c.h+1 ∧ (c.combine y).a=1 ∧ c.m ≤ (c.combine y).m ∧
    ((c.combine y).m=c.m → y.h=c.h-1) := by
  by_cases z : y.a=0
  · simp [Leading.Two.combine,Leading.Two.atHeight,z,f]
  have u : y.a= -1 := g.resolve_left z
  have v := l.resolve_left z
  simp [Leading.Two.combine,Leading.Two.atHeight,u,f,max_eq_left v.le,v.ne]
  split <;> omega

theorem jump_case (f : c.a=1) (g : y.a= -1) (l : c.h<y.h) :
    (c.combine y).h=y.h+1 ∧ (c.combine y).a= -1 := by
  simp [Leading.Two.combine,Leading.Two.atHeight,g,f,max_eq_right l.le,l.ne]
  split <;> omega

theorem no_equal (f : c.a=1) (g : y.a= -1) (l : c.h=y.h) : (c.combine y).a=0 := by
  simp [Leading.Two.combine,Leading.Two.atHeight,f,g,l]



theorem steady.low (f : steady t) (b : Bool) (p q : Parity.Letter)
    (l : let y := if changeDir p q then t.x else t.y
         y.a=0 ∨ Parity.orient b (disp p q)+y.h<t.c.h) :
    let r := t.next b p q
    allowed b p q t r=true ∧ steady r ∧ r.c.h=t.c.h+1 := by
  let k := Parity.orient b (disp p q)
  let y := if changeDir p q then t.x else t.y
  have g : (y.move k).a=0 ∨ (y.move k).a= -1 := by
    change y.a=0 ∨ y.a= -1
    unfold y; split
    · simp [Leading.Track.x,f.1]
    exact f.2.imp_right And.left
  obtain ⟨h,a,m,r⟩ := low_case f.1 g (show (y.move k).a=0 ∨ (y.move k).h<t.c.h from l)
  change (t.next b p q).c.h=t.c.h+1 at h
  change (t.next b p q).c.a=1 at a
  change t.c.m ≤ (t.next b p q).c.m at m
  have state : steady (t.next b p q) := by
    refine ⟨a,?_⟩
    cases d : changeDir p q
    · have u : (t.next b p q).y.a= -1 := by
        simp [Leading.Track.next,Leading.Track.update,d,Leading.Two.move,Leading.Track.x,f.1]
      have z : (t.next b p q).y.m= -t.c.m := by
        simp [Leading.Track.next,Leading.Track.update,d,Leading.Two.move,Leading.Track.x]
      exact .inr ⟨u,by omega⟩
    have u : (t.next b p q).y.a=t.y.a ∧ (t.next b p q).y.m=t.y.m := by
      simp [Leading.Track.next,Leading.Track.update,d,Leading.Two.move]
    have := f.2
    omega
  refine ⟨decide_eq_true ⟨by omega,?_⟩,state,h⟩
  by_cases d : changeDir p q=false
  · exact .inr (.inr ⟨h,.inl d⟩)
  have e := Bool.eq_true_of_not_eq_false d
  by_cases z : (t.next b p q).repeats=true
  · obtain ⟨i,j⟩ := of_decide_eq_true z
    have u : (t.next b p q).y.a=t.y.a ∧ (t.next b p q).y.m=t.y.m := by
      simp [Leading.Track.next,Leading.Track.update,e,Leading.Two.move]
    have := f.2
    have x := r (show (t.next b p q).c.m=t.c.m by omega)
    simp only [Leading.Two.move,y,e,ite_true,Leading.Track.x] at x
    exact .inr (.inl ⟨show k= -1 by omega,e⟩)
  exact .inr (.inr ⟨h,.inr (Bool.eq_false_iff.mpr z)⟩)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
