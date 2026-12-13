import Proofs.CompassParityLeading

/-! One pair of terms represents the refreshed and copied entries. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

structure Pair where
  c : Term
  y : Term
  deriving DecidableEq, Repr

def Pair.x (p : Pair) : Term := ⟨p.c.height,-p.c.coeff⟩

def Pair.valid (p : Pair) (v : Col) := Face v p.c.height p.c.coeff ∧ p.y.tracks v.y

def predict (d : Bool) (k : ℤ) (p : Pair) : Pair :=
  ⟨combine p.c ((if d then p.x else p.y).shift k),
    (if d then p.y else p.x).shift (-k)⟩

def initial (b : Bool) : Pair := ⟨⟨if b then 2 else 1,1⟩,⟨0,0⟩⟩

open Gate
variable {d b : Bool} {v : Col} {p : Pair} {k : ℤ}

theorem Pair.valid_x (h : p.valid v) : p.x.tracks v.x :=
  Term.tracks_mark h.1.x (neg_ne_zero.mpr h.1.ne)

theorem predict_sound (a : p.valid v) (e : (predict d k p).c.coeff≠0) :
    (predict d k p).valid (Col.step (pivot d k v)) := by
  cases d
  · exact ⟨combine_sound a.1.c a.1.ne (Term.tracks_shift k a.2) e,
      Term.tracks_shift (-k) (Pair.valid_x a)⟩
  exact ⟨combine_sound a.1.c a.1.ne (Term.tracks_shift k (Pair.valid_x a)) e,
    Term.tracks_shift (-k) a.2⟩

theorem predict_rise (d : Bool) (k : ℤ) (p : Pair) :
    p.c.height < (predict d k p).c.height := combine_height _ _

theorem initial_sound (b : Bool) : (initial b).valid (side b (Col.step origin)) := by
  cases b
  · exact ⟨Crest.lower (v:=origin) (cap_zero _) mark_one (by decide),rfl⟩
  have c : Mark origin.dual.c 1 1 := by
    simpa [origin,Col.dual] using Mark.of_top (top_T 1)
  change (initial true).valid (Col.step origin).dual
  rw [dual_step]
  exact ⟨Crest.lower (v:=origin.dual) (by simp [origin,Col.dual]; exact cap_zero _) c (by decide),
    by simp [Term.tracks,initial,origin,Col.step,Col.dual]⟩

theorem side_move (b d : Bool) (k : ℤ) (v : Col) :
    side b (Col.step (pivot d k v)) = Col.step (pivot d (orient b k) (side b v)) := by
  cases b
  · rfl
  simp [side,orient,dual_step,dual_pivot]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
