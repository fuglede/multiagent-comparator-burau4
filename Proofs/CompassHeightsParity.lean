import Proofs.CompassHeightsTwo

/-! The imbalance of descending crossings determines the signed loop counts. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

/-- Descents at even positions minus those at odd positions, starting at position zero. -/
def tilt : List Bool → ℤ
  | [] => 0
  | true::w => -tilt w
  | false::w => 1 - tilt w

def signed (d : Bool) : List Piece → ℤ
  | [] => 0
  | .loop e :: s => (if d = e then 1 else 0) + signed d s
  | .cross _ :: s => -signed d s

theorem signed_bound (d : Bool) (s : List Piece) :
    |signed d s| ≤ (s.count (.loop d) : ℤ) ∧ signed d s % 2 = (s.count (.loop d) : ℤ) % 2 := by
  induction s with
  | nil => simp [signed]
  | cons b s ih =>
    cases b with
    | loop e | cross e =>
      cases d <;> cases e <;> simp [signed,abs_le] at ih ⊢ <;> omega

theorem xy (s : List Piece) :
    (position s).1 = signed true s - 2*tilt (spine s) ∧
    (position s).2.1 = signed false s + 2*tilt (spine s) := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons b s ih =>
    rw [show position (b::s) = act b (position s) from rfl,spine.eq_def]
    cases b with
    | loop d | cross d =>
      cases d <;> simp [act,signed,tilt,ih.1,ih.2] <;> omega

variable {m : ℕ} {s : List Piece}

theorem Shape.signed_counts (h : Shape m s) (d : Bool) :
    2 * |tilt (spine s)| ≤ (s.count (.loop d) : ℤ) ∧ Even (s.count (.loop d)) := by
  have he := xy s
  rw [h.origin] at he
  have hb := signed_bound d s
  rw [Nat.even_iff]
  rw [abs_le] at hb
  cases d <;> simp only [abs_eq_max_neg] at he hb ⊢ <;> omega

theorem q_count (s : List Piece) :
    (expand s).count false = 3*(spine s).count false +
      s.count (.loop true) + s.count (.loop false) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [expand_cons,List.count_append]
    cases b with
    | loop d | cross d => cases d <;> simp [spine,emit] <;> omega


theorem tilt_one {w : List Bool} {k : ℤ} (hb : Band 1 k w) :
    tilt w = if k = 0 then -(w.count false : ℤ) else w.count false := by
  induction w generalizing k with
  | nil => simp [tilt]
  | cons d w ih =>
    rw [band_cons] at hb
    have := hb.2.start
    cases d <;> rw [tilt,ih hb.2] <;> simp at this ⊢ <;> split_ifs <;> omega

theorem Shape.spine_length (h : Shape m s) : (spine s).length = 2*(spine s).count false := by
  have := Compass.counts (spine s)
  have := h.level
  unfold rise at this
  omega

theorem Shape.width_five (h : Shape 1 s) (hi : IdentityCycle (expand s)) :
    let r := (spine s).count false
    let q := (expand s).count false
    7*r ≤ q ∧ 28 ≤ q+r ∧ q%2 = r%2 ∧ 25 ≤ q := by
  have ha := h.signed_counts true
  have hb := h.signed_counts false
  have ht := tilt_one (k := 0) (w := spine s) (by simpa using h.floor)
  simp [ht,Nat.even_iff] at ha hb
  have := color_limit hi true
  have := color_limit hi false
  have := h.spine_length
  have := q_count s
  dsimp only
  omega
end
end Burau4.Compass.Heights
