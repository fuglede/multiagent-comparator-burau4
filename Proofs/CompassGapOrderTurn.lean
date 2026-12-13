import Proofs.CompassGapOrderStraight

/-! A larger negative shift at a sign change is safe unless it creates a repeated pair. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise
noncomputable section

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}

theorem fresh (a : succeeds b (p::w)=true)
    (n : saved b p w≠some (topPair b (p::w)))
    (f : Col.Cap (leadX b p w+observed b (p::w)) (height b (p::w)-3)) :
    Gap (Parity.side b (point p w)) := by
  rw [c_point,leadX] at f
  apply sufficient (i:=height b (p::w)-2) (f.mono (by omega))
  intro k l
  rw [← c_point] at l
  exact n (((copy_pair a).shift k).forced (save l))

theorem safe_switch (a : succeeds b (p::q::w)=true)
    (d : changeDir p q=true)
    (l : height b (p::q::w)=height b (q::w)+1)
    (n : saved b p (q::w)≠some (topPair b (p::q::w))) :
    Gap (Parity.side b (point p (q::w))) := by
  apply fresh a n
  let k := Parity.orient b (disp p q)
  let z := pivot true k (Parity.side b (point q w))
  have pz : Col.step z=Parity.side b (point p (q::w)) := by rw [point_move,side_move,d]
  have x := (exposed (rises (succeeds_tail a)).le).1
  have y : Col.Peak z.y (k+height b (q::w)) := x.shift k
  have c : Col.Peak z.c (height b (q::w)) := point_height _ _ _
  have g : k≠0 := by
    have s : p.2≠q.2 := by intro e; simp [changeDir,e,Crest.flip] at d
    exact (switch_data (succeeds_reduced a) s b).1
  have r : k<0 := by
    by_contra! h
    have t := (dominant y c.cap (by omega)).2
    rw [pz] at t
    have := t.unique (point_height _ _ _)
    omega
  have f : Col.Cap (UnitRise.defect z) (height b (q::w)) :=
    (y.cap.shift 1).add c.cap (by omega) le_rfl
  have e := active_cap f
  rw [pz,← c_point] at e
  exact e.mono (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
