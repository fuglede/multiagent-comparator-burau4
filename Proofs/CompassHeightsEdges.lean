import Proofs.CompassHeightsParity

/-! The two extreme levels can only be reached by different loop types. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

variable {n : ℕ} {m k : ℤ} {s : List Piece}

theorem inset (d : Bool) (hs : Band m k (spine s)) (hd : Piece.loop d ∉ s) :
    Band (3*m+1) (3*k+d.toNat) (expand s) := by
  induction s generalizing k with
  | nil =>
    have := hs.start
    cases d <;> simp [expand] <;> omega
  | cons b s ih =>
    rw [List.mem_cons,not_or] at hd
    rw [expand_cons,band_append]
    cases b with
    | loop e =>
      rw [spine] at hs
      have := hs.start
      rw [show rise (emit (.loop e)) = 0 by cases e <;> simp [emit],add_zero]
      refine ⟨?_,ih hs hd.2⟩
      cases d <;> cases e <;> simp [emit,band_cons] at hd ⊢ <;> omega
    | cross e =>
      rw [spine,band_cons] at hs
      have := hs.2.start
      rw [show 3*k+d.toNat + rise (emit (.cross e)) = 3*(k+rise [e])+d.toNat by
        cases e <;> simp [emit] <;> omega]
      refine ⟨?_,ih hs.2 hd.2⟩
      cases d <;> cases e <;> simp [emit,band_cons] at this ⊢ <;> omega

theorem Tight.both (h : Tight n 1 (expand s)) (d : Bool) :
    2 ≤ s.count (.loop d) := by
  have he := (h.shape.signed_counts d).2
  suffices .loop d ∈ s by
    have := List.count_pos_iff.mpr this
    rw [Nat.even_iff] at he
    omega
  by_contra hn
  have hs := inset d h.shape.floor hn
  have := h.residue
  rw [show 3*(↑(n/3 : ℕ):ℤ)+1 = ↑(n-1 : ℕ) by omega] at hs
  have := h.least _ _ _ h.toIdentityCycle hs
  omega

theorem Tight.limits (h : Tight n 1 (expand s)) :
    let r := (spine s).count false
    let q := (expand s).count false
    3*r+4 ≤ q ∧ 28 ≤ q+r ∧ q%2 = r%2 ∧ 22 ≤ q := by
  have := h.both true
  have := h.both false
  have := color_limit h.toIdentityCycle true
  have := color_limit h.toIdentityCycle false
  have := h.shape.spine_length
  have := q_count s
  have ha := Nat.even_iff.mp (h.shape.signed_counts true).2
  have hb := Nat.even_iff.mp (h.shape.signed_counts false).2
  dsimp only
  omega

end
end Burau4.Compass.Heights
