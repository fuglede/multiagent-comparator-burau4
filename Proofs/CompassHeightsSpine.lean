import Proofs.CompassHeightsReversals

/-! Collapse the triples of levels. Only the cubic pieces change the new height. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

def spine : List Piece → List Bool
  | [] => []
  | .loop _ :: s => spine s
  | .cross d :: s => d :: spine s

variable {m k : ℤ} {s t : List Piece}

theorem expand_append : expand (s++t) = expand s ++ expand t := by simp [expand]

theorem expand_cons (b : Piece) : expand (b::s) = emit b ++ expand s := rfl

theorem rise_expand (s : List Piece) : rise (expand s) = 3 * rise (spine s) := by
  induction s with
  | nil => simp [spine,expand]
  | cons b s ih =>
    rw [expand_cons,rise_append,ih]
    cases b with
    | loop d | cross d => cases d <;> simp [emit,spine] <;> omega

theorem count_crossings (hk : k % 3 = 1) :
    crossings k (expand s) = (spine s).length := by
  induction s generalizing k with
  | nil => rfl
  | cons b s ih =>
    rw [expand_cons,crossings_append,ih (centered b hk)]
    cases b with
    | loop d | cross d =>
      cases d <;> simp [spine,emit,crossings,charge] <;> (try split_ifs) <;> omega

theorem strip_iff :
    Band (3*m+2) (3*k+1) (expand s) ↔ Band m k (spine s) := by
  induction s generalizing k with
  | nil => simp [expand,spine]; omega
  | cons b s ih =>
    rw [expand_cons,band_append,← add_right_comm,add_assoc]
    cases b with
    | loop d =>
      have hz : rise (emit (.loop d)) = 0 := by cases d <;> simp [emit]
      rw [hz,zero_add,ih,spine]
      exact ⟨And.right,fun h => ⟨by have := h.start; cases d <;> simp [emit,band_cons] <;> omega,h⟩⟩
    | cross d =>
      rw [spine,band_cons,show 3*k+(rise (emit (.cross d))+1) = 3*(k+rise [d])+1
        by cases d <;> simp [emit] <;> omega,ih]
      have h := @Band.start (spine s) m (k+rise [d])
      cases d <;> simp [emit,band_cons] at h ⊢ <;> grind

/-- No cyclic piece boundary starts a reversal that only bounced on the near side. -/
def Far (s : List Piece) : Prop :=
  ∀ l r, s = l ++ r → ∀ d m w,
    expand (r++l) ≠ [d,d,d] ++ pause (!d) m ++ [!d,!d,!d] ++ w

theorem Tight.far {n : ℕ} (h : Tight n 1 (expand s)) : Far s := by
  rintro l r rfl d m w he
  rw [expand_append] at h he
  have ht := h.turn
  rw [he] at ht
  exact ht.no_reversal m d (by rw [rise_expand]; omega)

end
end Burau4.Compass.Heights
