import Proofs.CompassParityWitness

/-! A stopped scan certifies exact cancellation of two nonzero Laurent coefficients. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

variable {b : Bool} {p q : Letter} {w : Walk} {s : Pair}

theorem combine_zero {x y : Term} (n : x.coeff≠0) :
    (combine x y).coeff=0 ↔ y.height=x.height ∧ y.coeff= -x.coeff := by
  unfold combine; split_ifs <;> dsimp <;> omega

theorem pivot_tie {v : Col} {d : Bool} {k : ℤ} (t : s.valid v)
    (a : (predict d k s).c.coeff=0) :
    Mark (pivot d k v).y s.c.height (-s.c.coeff) := by
  let y := (if d then s.x else s.y).shift k
  have g : y.tracks (pivot d k v).y := by
    cases d
    · exact Term.tracks_shift k t.2
    exact Term.tracks_shift k (Pair.valid_x t)
  have e : y.height=s.c.height ∧ y.coeff= -s.c.coeff :=
    (combine_zero t.1.ne).mp a
  unfold Term.tracks at g
  rw [e.1,e.2,ite_eq_right (neg_ne_zero.mpr t.1.ne)] at g
  exact g

theorem straight_required {d : Bool} {k : ℤ} (n : s.c.coeff≠0)
    (a : (predict d k s).c.coeff=0) : d=true → k=0 := by
  rintro rfl
  have u := ((combine_zero (y:=s.x.shift k) n).mp a).1
  simp [Pair.x,Term.shift] at u
  omega

def incoming (b : Bool) (p q : Letter) (w : Walk) :=
  pivot (changeDir p q) (orient b (disp p q)) (side b (point q w))

theorem tie_at (g : report b q w=some s) (a : (along b p q s).c.coeff=0) :
    ∃ h c, c≠0 ∧ Mark (incoming b p q w).c h c ∧ Mark (incoming b p q w).y h (-c) := by
  have z := report_sound g
  refine ⟨_,_,z.1.ne,?_,pivot_tie z a⟩
  unfold incoming
  cases changeDir p q <;> exact z.1.c


def tie (b : Bool) (p q : Letter) (w : Walk) :=
  ∃ h c, c≠0 ∧ Mark (incoming b p q w).c h c ∧ Mark (incoming b p q w).y h (-c)

theorem c_point (b : Bool) (p : Letter) (w : Walk) :
    observed b (p::w)=(side b (point p w)).c := by
  cases b <;> simp [observed,side,Col.dual,point_c]

theorem tie.decrease (t : tie b p q w) :
    (observed b (p::q::w)).degree ≤ (observed b (q::w)).degree := by
  obtain ⟨h,c,n,f,y⟩ := t
  obtain ⟨d,x⟩ := jet y
  obtain ⟨a,z⟩ := jet f
  have g := (refresh x z).c
  rw [neg_add_cancel] at g
  have r := g.drop.cap
  rw [add_sub_cancel_right] at r
  have e : observed b (q::w)=(incoming b p q w).c := by
    rw [c_point,incoming]
    cases changeDir p q <;> rfl
  rw [e,show (incoming b p q w).c.degree=(h : WithBot ℤ) from f.peak n,
    c_point,point_move,side_move]
  exact r
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
