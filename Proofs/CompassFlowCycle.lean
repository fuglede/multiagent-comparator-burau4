import Proofs.CompassFlow
import Proofs.CompassFlip

/-! A closed chain of locally separated pieces rules out the
cyclic square relation. An open chain also gives a corner test. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

theorem scalar_low {w : List Bool} {a : ℕ} (h : pencil w = scalar a) :
    low false false w = a := by
  have he : bridge false false w = X^a * disc := by
    rw [bridge,h,scalar,mul_smul_comm,mul_one,smul_mul_assoc,show edge false = projector from rfl,
      proj_square,Matrix.smul_apply,Matrix.smul_apply]
    simp [projector]
  have hc : disc.coeff 0 ≠ 0 := by simp [disc,coeff_zero_eq_eval_zero]
  have hn : disc ≠ 0 := fun h => hc (by simp [h])
  rw [low,he,natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) hn,natTrailingDegree_X_pow,
    Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero hc),add_zero]

theorem Flow.no_square {i j : ℕ} {w : List Bool} (f : Flow i j w) (hc : j ≤ i) :
    ¬ Square w := by
  intro h
  obtain ⟨hm,hk⟩ := f.pass false [] (empty_margin _ _)
  rw [List.nil_append] at hm hk
  have hm' : margin false w i := by
    obtain ⟨d,hd,he⟩ := hm
    exact ⟨d,hd,by omega⟩
  have hg := (f.pass false w hm').2
  have hs : pencil (w++w) = scalar (high w * 2) := by rw [pencil_append,← pow_two,h.eq]
  rw [scalar_low hs] at hg
  rw [empty_low] at hk
  have hz := h.closed
  have hn := h.nonempty
  unfold high at hg
  unfold Closed at hz
  have hw : w.count true ≤ w.length := List.count_le_length
  omega

theorem Flow.no_rotated_square {i j : ℕ} {w r : List Bool} (f : Flow i j r) (hc : j ≤ i)
    (hr : w ~r r) : ¬ Square w :=
  fun h => f.no_square hc (h.rotate hr)

theorem Flow.corner {i j n : ℕ} {w l r : List Bool} (f : Flow i j w)
    (hl : low true false l ≤ i) (hn : j + low false true r < n) :
    pencil (join (l++w) n r) 0 0 ≠ 0 := by
  have hh : margin true l i := ⟨0,row_zero _ _,by omega⟩
  rw [← bridge_corner]
  exact ((f.pass true l hh).1.close hn).1

end
end Burau4.Compass
