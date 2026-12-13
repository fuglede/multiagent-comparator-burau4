import Proofs.CompassHexTriangle

/-! The Q steps in a return form a closed six-direction path.
The pair bound controls the shift of the returned line. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def imbalance (w : List Bool) := (hist w 0 : ℤ) - hist w 3

theorem balanced_pairs {w : List Bool} (hb : Hex.Balanced (Hex.path w)) :
    2*(w.count false : ℤ)^2 + 6*imbalance w ^ 2 ≤ spread w + 24*badPairs w := by
  have hs := Hex.score_bound _ hb
  simp only [Hex.score,Hex.h_hist,Hex.bad_path] at hs
  have hh := (misses_spec w).1
  unfold spread imbalance
  rw [hist_misses] at hh ⊢
  dsimp only at hh ⊢
  rw [← hh]
  linarith only [hs]

variable {w : List Bool} {a : ℕ}

theorem Carries.endpoint (h : Carries w true) :
    coord w 0 = 1 ∧ coord w 1 = -1 ∧ coord w 2 = 1 := by
  obtain ⟨b,hb⟩ := (carries_iff_phase _).mp h
  have he (i : Fin 3) : (pencil w * projector) i 0 = rightSide w i 0 := by
    simp [rightSide,vec,Matrix.mul_apply,Fin.sum_univ_three,projector]
  have hs : ((-1 : ℤ)^w.length)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
  simp [coord,he,h.right hb,phase_one,vec,← pow_two,hs]

theorem Carries.balanced (h : Carries w true) : Hex.Balanced (Hex.path w) := by
  have hh := hist_coord w
  dsimp only at hh
  have := h.endpoint
  simp only [Hex.Balanced,Hex.h_hist]
  omega

theorem Carries.area (h : Carries w true) (hp : link w = phase w a * disc) :
    6*((a : ℤ) + w.count false) + spread w + 6*imbalance w ^ 2 ≤ 2*(w.count false : ℤ)^2 := by
  have he := deficit_eq w
  unfold deficit at he
  dsimp only at he
  rw [link_phase_index hp] at he
  linarith only [he,balanced_pairs h.balanced]

theorem Carries.phase_bound (h : Carries w true) (hp : link w = phase w a * disc) :
    3*(a + w.count false) ≤ (w.count false)^2 := by
  have hs : 0 ≤ spread w := by
    unfold spread
    obtain ⟨x,y,z⟩ := misses w
    dsimp only
    positivity
  have ht : 3*((a : ℤ) + w.count false) ≤ (w.count false : ℤ)^2 := by
    linarith only [h.area hp,hs,sq_nonneg (imbalance w)]
  exact_mod_cast ht

end
end Burau4.Compass.OpenSlot
