import Proofs.CompassParityOrbit

/-! Every successful extension strictly raises the degree of the unshifted last entry. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open Gate

def observed (b : Bool) (w : Walk) := (side b (output (Y w))).c

variable {b : Bool} {p q : Letter} {w : Walk} {s : Pair}

theorem point_c (p : Letter) (w : Walk) : (point p w).c=(output (Y (p::w))).c := by
  rw [point,col_change p.1 0 (sign p.2) (sign p.2) (x:=Y (p::w)) (y:=Y (p::w)) rfl]
  simp [Crest.flip,pivot,frontCol,look,output]
  split <;> rfl

theorem report_peak (e : report b p w=some s) :
    Col.Peak (observed b (p::w)) s.c.height := by
  have a := (report_sound e).1
  have g : observed b (p::w)=(side b (point p w)).c := by
    cases b <;> simp [observed,side,Col.dual,point_c]
  rw [g]
  exact a.c.peak a.ne

theorem observed_empty (b : Bool) :
    Col.Peak (observed b []) (if b then 1 else 0) := by
  rw [observed,show Y []=1 from map_one exchange]
  cases b
  · simpa [side,output,tailCol,X_one] using mark_one.peak (by decide)
  simpa [side,output,tailCol,X_one,Col.dual] using
    (Mark.of_top (top_T 1)).peak (by decide)

theorem rise (a : succeeds b (p::w)=true) :
    ∃ i j, Col.Peak (observed b w) i ∧ Col.Peak (observed b (p::w)) j ∧ i<j := by
  obtain ⟨s,e⟩ := Option.isSome_iff_exists.mp a
  cases w with
  | nil =>
    have u := report_peak e
    simp [report] at e
    rw [← e] at u
    exact ⟨_,_,observed_empty b,u,by cases b <;> decide⟩
  | cons q w =>
    obtain ⟨r,h,_,rfl⟩ := report_prev e
    exact ⟨_,_,report_peak h,report_peak e,predict_rise _ _ _⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
