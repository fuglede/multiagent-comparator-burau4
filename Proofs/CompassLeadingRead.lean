import Proofs.CompassLeadingTrack

/-! Translate the two tests on integer data into strict growth and uniqueness of descent. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

variable {b : Bool} {v : Walk} {p q : Parity.Letter} {t : Track}

def Track.repeats (t : Track) := decide (t.c.a= -t.y.a ∧ t.c.m= -t.y.m)
def Track.next (t : Track) (b : Bool) (p q : Parity.Letter) :=
  t.update (changeDir p q) (Parity.orient b (disp p q))

def accurate (b : Bool) (p : Parity.Letter) (v : Walk) (t : Track) :=
  t.valid (Parity.side b (point p v))

theorem accurate.height_eq (a : accurate b p v t) : height b (p::v)=t.c.h :=
  (point_height _ _ _).unique (a.1.c.mark.peak a.2.1)

theorem accurate.pair (a : accurate b p v t) :
    topPair b (p::v)=(t.c.a,t.c.m) := by
  rw [topPair,Descent.edge,a.height_eq,c_point]
  exact Prod.ext a.1.c.mark.coeff a.1.c.next

theorem accurate.moves (a : accurate b q v t) (p : Parity.Letter) :
    let r := t.next b p q
    (r.c.a≠0 ↔ height b (q::v)<height b (p::q::v)) ∧
    (r.c.a≠0 → accurate b p (q::v) r) := by
  let r := t.next b p q
  have d := Track.compute a (changeDir p q) (Parity.orient b (disp p q))
  have g : Double (Parity.side b (point p (q::v))) r.c.h r.c.a r.c.m ∧
      r.y.reads (Parity.side b (point p (q::v))).y := by
    rw [point_move,side_move]; exact d
  have m (n : r.c.a≠0) : accurate b p (q::v) r := ⟨g.1,n,g.2⟩
  refine ⟨⟨fun n => ?_,fun h e => ?_⟩,m⟩
  · rw [a.height_eq,(m n).height_eq]
    exact Two.combine_height _ _
  have f := g.1.c
  change r.c.a=0 at e
  rw [e] at f
  have l : r.c.h=t.c.h+1 := Two.cancelled _ _ e
  have z := (point_height b p (q::v)).le f.drop.cap
  have := a.height_eq
  omega



theorem accurate.repeated (a : accurate b p v t) (u : succeeds b (p::v)=true) :
    t.repeats=true ↔ saved b p v=some (topPair b (p::v)) := by
  let y := other b p v
  have g : t.y.reads y := a.2.2
  have c := copy_pair u
  rw [Track.repeats,decide_eq_true_eq,a.pair]
  by_cases z : t.y.a=0
  · rw [Two.reads,ite_eq_left z] at g
    constructor
    · rintro ⟨f,_⟩
      exact (a.2.1 (by omega)).elim
    intro e
    rw [e,records] at c
    exact (c.nonzero g).elim
  rw [Two.reads,ite_eq_right z] at g
  have f : stored y (-t.y.a,-t.y.m) :=
    ⟨t.y.h,by simp only [neg_neg]; exact g,neg_ne_zero.mpr z⟩
  rw [c.forced f,Option.some.injEq,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
