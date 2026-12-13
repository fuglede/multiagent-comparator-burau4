import Proofs.CompassDescentDecode

/-! A single step separating two opposite climbs must have three consecutive equal signs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

def down (p : Parity.Letter) (w : Walk) := ∀ b, height b (p::w) ≤ height b w

structure Bridge (r p q : Parity.Letter) (w : Walk) : Prop where
  reduced : FreeGroup.IsReduced (r::p::q::w)
  up : holds q w
  fall : down r (p::q::w)

variable {r p q : Parity.Letter} {w : Walk} {b : Bool}

theorem Bridge.dip (a : Bridge r p q w) :
    ∃ b, height b (p::q::w)<height b (q::w) := by
  by_contra! h
  obtain ⟨b,t⟩ := escape a.reduced h
  exact t.not_ge (a.fall b)

theorem Bridge.like (a : Bridge r p q w) : r.2=p.2 ∧ p.2=q.2 := by
  obtain ⟨b,h⟩ := a.dip
  obtain ⟨u,t⟩ := transfer (FreeGroup.isReduced_cons_cons.mp a.reduced).2 a.up h
  refine ⟨?_,u⟩
  by_contra g
  have v := switch_rise (b:=!b) a.reduced g (by omega)
  exact v.not_ge (a.fall _)

theorem exposed (e : height b w ≤ height b (q::w)) :
    Col.Peak (Parity.side b (point q w)).x (height b (q::w)) ∧
    Col.Cap ((Parity.side b (point q w)).x+observed b (q::w)) (height b (q::w)-1) := by
  obtain ⟨h,c,t⟩ := hold_iff.mp e
  have r := (point_height b q w).unique (t.c.peak t.ne)
  rw [c_point,r]
  exact ⟨t.x.peak (neg_ne_zero.mpr t.ne),cap_sum t⟩

theorem delayed (e : height b (p::q::w) ≤ height b (q::w)) :
    Col.Peak (incoming b p q w).y (height b (q::w)) ∧
    Col.Cap ((incoming b p q w).y+observed b (q::w)) (height b (q::w)-1) := by
  have local_step {v : Col} {h : ℤ} (g : Col.Peak v.c h) (s : Col.Cap (Col.step v).c h) :
      Col.Peak v.y h ∧ Col.Cap (v.y+v.c) (h-1) := by
    rw [show (Col.step v).c = previous v.swap from rfl] at s
    rw [show v.c=v.swap.c from rfl] at g
    have t := held_face g s
    rw [show v.y=v.swap.x from rfl,show v.c=v.swap.c from rfl]
    exact ⟨t.x.peak (neg_ne_zero.mpr t.ne),cap_sum t⟩
  have g : Col.Peak (incoming b p q w).c (height b (q::w)) := by
    rw [incoming_c]; exact measured _ _
  have s : Col.Cap (Col.step (incoming b p q w)).c (height b (q::w)) := by
    rw [incoming_step,← c_point]; exact (measured _ _).cap.mono e
  have t := local_step (v:=incoming b p q w) g s
  rw [incoming_c] at t
  exact t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
