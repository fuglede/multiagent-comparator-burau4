import Proofs.CompassContinuationPowers

/-! A positive leading term propagates along equal displacements even beyond the last falling step. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

structure Ray (b : Bool) (p q : Parity.Letter) (w : Walk) (k h j : ℤ) : Prop where
  same : p.2=q.2
  c : PosAt (observed b (q::w)) h
  e : PosAt (errorAt b p q w) j
  x : Col.Cap (T k*leadX b q w+observed b (q::w)) (j+1)

variable {b : Bool} {r p q : Parity.Letter} {w : Walk} {s k h j : ℤ}

theorem LocalShape.start (a : LocalShape b q w s j) (u : p.2=q.2)
    (l : Parity.orient b (disp p q)=s) :
    Ray b p q w 0 (height b (q::w)) j := by
  unfold LocalShape at a
  refine ⟨u,?_,?_,?_⟩
  · rw [c_point]; exact ⟨1,a.c,by decide⟩
  · rw [errorAt,straight_input u,l,c_point]; exact a.lead
  rw [T_zero,one_mul,c_point]
  exact a.behind.mono (by omega)

theorem ray_term {f : R} (e : PosAt f j) : PosAt (C' 0*f) (j+1) := by
  simp only [C',neg_zero,T_zero,mul_one,add_mul,one_mul]
  rw [add_comm,add_comm j 1]
  exact (e.shift 1).plus e.peak.cap (by omega)

theorem Ray.read (a : Ray b p q w k h j) : height b (q::w)=h :=
  (measured _ _).unique a.c.peak

theorem Ray.update (a : Ray b p q w k h j) :
    PosAt (observed b (p::q::w)) (max (j+1) (h-1)) := by
  rw [refresh_c,show h-1= -1+h by omega]
  exact (ray_term a.e).add (a.c.shift (-1))

theorem Ray.equation (a : Ray b p q w k h j) (u : r.2=p.2)
    (d : Parity.orient b (bend r p q)=k-1) :
    errorAt b r p (q::w)=C' 0*errorAt b p q w +
      T (-1)*(T k*leadX b q w+observed b (q::w)) := by
  rw [errorAt,copied u a.same,d,refresh_c,errorAt,mul_add (T (-1)),← mul_assoc,← T_add,
    show -1+k=k-1 by omega,leadX]
  ring

theorem Ray.next (a : Ray b p q w k h j) (u : r.2=p.2)
    (d : Parity.orient b (bend r p q)=k-1) :
    Ray b r p (q::w) 1 (max (j+1) (h-1)) (j+1) := by
  refine ⟨u,a.update,?_,?_⟩
  · rw [a.equation u d]
    exact (ray_term a.e).plus (a.x.shift (-1)) (by omega)
  rw [new_error]
  exact (a.e.peak.cap.shift 2).neg.mono (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
