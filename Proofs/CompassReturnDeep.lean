import Proofs.CompassReturnThree

/-! Above depth three, the degree cost and both coefficient updates are forced by the sign choice. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t m n f : ℤ}

theorem Data.same (u : Data b p q w k h j a t m n f)
    (d : height b (p::q::w)<height b (q::w)) (s : r.2=p.2)
    (l : height b (r::p::q::w)<height b (p::q::w)) (z : 4≤h-j) :
    Data b r p (q::w) (1+Parity.orient b (disp r p)) (h-1) (j+1) a t m (n+t+f) (-t) := by
  have g := u.stable z
  have level := (u.like d s l g.mark u.ne).2
  refine ⟨g,?_,?_,u.ne,u.nz⟩
  · rw [errorAt,straight_input s,show Parity.orient b (disp r p)=k-1 by omega]
    exact u.passive
  rw [incoming,show changeDir r p=false by simp [changeDir,s,Crest.flip]]
  let i := Parity.orient b (disp r p)
  change Mark (T (1+i)*(T (-i)*leadX b p (q::w))+_) _ _
  rw [shift_back,show j+1+1=j+2 by omega]
  exact u.active.mark

theorem Data.turn (u : Data b p q w k h j a t m n f)
    (red : FreeGroup.IsReduced (r::p::q::w)) (s : r.2≠p.2)
    (l : height b (r::p::q::w)<height b (p::q::w)) (z : 4≤h-j) :
    Data b r p (q::w) (k-1+Parity.orient b (disp r p)) (h-1) (j+2) a (-t) m (-n) 0 := by
  have g := u.stable z
  have x := smaller (negative g).mark u.active.mark.cap (by omega)
  rw [add_comm,add_neg_cancel_right] at x
  have level := (against red s l g.mark u.ne x (neg_ne_zero.mpr u.ne)).2
  refine ⟨g,?_,?_,u.ne,neg_ne_zero.mpr u.nz⟩
  · rw [errorAt,(switch_data red s b).2,show Parity.orient b (disp r p)=1 by omega]
    exact u.active
  have e : changeDir r p=true := by
    cases t : r.2 <;> cases v : p.2 <;> simp [changeDir,Crest.flip,sign,t,v] at s ⊢
  rw [incoming,e]
  let i := Parity.orient b (disp r p)
  change Mark (T (k-1+i)*(T (-i)*(Parity.side b (point p (q::w))).y)+_) _ _
  rw [shift_back]
  exact u.passive.mark.pad (by omega)

open Gate

theorem Data.no_end (u : Data b p q w k h j a t m n f)
    (d : height b (p::q::w)<height b (q::w)) :
    output (Y (p::q::w))≠output (Y []) := by
  intro e
  rw [show Y []=1 from map_one exchange] at e
  have z : point p (q::w)=origin := by
    rw [point,col_change p.1 p.1 (sign p.2) (sign p.2) e]
    simp [Crest.flip,power,pivot,frontCol,look,tailCol,axis_matrix,diagonalStep,origin,
      Col.swap,Col.change,exchange_b]
  exact ((u.copy d).peak (neg_ne_zero.mpr u.ne)).ne (by rw [z,(start_side b).2.1,mul_zero])

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
