import Proofs.CompassGapsParity

/-! A Q step incident to T is a possible swap. An even gap
beginning and ending with Q uses two such incidences but no swap.
Changing the starting color tests all three pivots. -/
namespace Burau4.Compass
open ReflectionWords
noncomputable section

def incident : Color → Bool → ℕ
  | none, _ => 0
  | some _, d => (!d).toNat

def touches : Color → List Bool → ℕ
  | _, [] => 0
  | i, d::l => incident i d + touches (next i d) l

def unmatched (b : Bool) : Color → ℕ
  | none => (!b).toNat
  | some _ => b.toNat

def doubleQ (b : Bool) : Color → Bool → ℕ
  | some false, false => b.toNat
  | _, _ => 0

def lost : Bool → Color → List Bool → ℕ
  | _, _, [] => 0
  | b, i, d::l => doubleQ b i d + lost (update b i) (next i d) l

def losses (i : Color) (l : List Bool) := lost (lastBit false (route i l)) i l

theorem bit_step (b : Bool) (i : Color) (d : Bool) :
    tick b i + 2 * doubleQ b i d + unmatched (update b i) (next i d) =
      incident i d + unmatched b i := by
  rcases i with _|(_|_) <;> cases b <;> cases d <;> decide

theorem touch_count (b : Bool) (i : Color) (l : List Bool) :
    oddGaps b (route i l) + 2 * lost b i l +
      unmatched (lastBit b (route i l)) (finish i l) =
    touches i l + unmatched b i := by
  induction l generalizing i b with
  | nil => simp [route,oddGaps,lost,lastBit,finish,touches]
  | cons d l ih =>
    have := bit_step b i d
    have := ih (update b i) (next i d)
    rw [route,oddGaps,lost,lastBit,finish,touches]
    omega

theorem Square.touches_eq {w : List Bool} (h : Square w) (ho : w.length % 2 = 1)
    (i : Color) : touches i w = swaps (route i w) + 2*losses i w := by
  have he := touch_count (lastBit false (route i w)) i w
  rw [(closed_iff _ _).mp h.closed,lastBit_reset (h.gap_count i ho).1 (lastBit false (route i w)) false] at he
  exact (Nat.add_right_cancel he).symm

theorem touch_sum (w : List Bool) :
    touches none w + touches (some true) w + touches (some false) w = 2*w.count false := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    cases d <;> simp [touches,incident,next] <;> omega

def totalLoss (w : List Bool) :=
  losses none w + losses (some true) w + losses (some false) w

theorem Square.incidence {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) (i : Color) :
    5 + 2*losses i w ≤ touches i w := by
  rw [h.touches_eq ho i]
  exact Nat.add_le_add_right (h.gap_count i ho).2 _

theorem Square.eight {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) :
    8 + totalLoss w ≤ w.count false := by
  have := touch_sum w
  have := h.incidence ho none
  have := h.incidence ho (some true)
  have := h.incidence ho (some false)
  unfold totalLoss
  omega

theorem Square.eight_minority {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) :
    8 ≤ minority w := by
  have := h.eight ho
  have ht := h.flip_dir.eight (by simpa [flip] using ho)
  rw [(flip_counts _).1] at ht
  unfold minority
  omega

end
end Burau4.Compass
