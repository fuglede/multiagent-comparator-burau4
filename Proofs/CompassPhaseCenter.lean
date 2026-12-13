import Proofs.CompassPhases
import Proofs.CompassRayJet

/-! At -1 the surviving coordinate and its derivative determine
the sum of the two exponents. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

theorem phase_slope (w : List Bool) (a : ℕ) :
    slope (phase w a) = -(a : ℤ) * eval (-1) (phase w a) := by
  have he := Ray.slope_power a
  unfold slope at *
  simp only [phase,derivative_mul,derivative_C,eval_mul,eval_add,eval_zero,he]
  ring

variable {w : List Bool} {a b : ℕ}

theorem phase_jets (hz : pencil w 0 0 = 0)
    (ha : planeSum w = phase w a) (hb : planeTwist w = phase w b) :
    let A := pencil w 1 0
    let B := pencil w 2 0
    slope A + slope B = -(a : ℤ) * (eval (-1) A + eval (-1) B) ∧
    slope A + eval (-1) B - slope B = -(b : ℤ) * (eval (-1) A - eval (-1) B) ∧
    eval (-1) A + eval (-1) B ≠ 0 := by
  have h₁ := phase_slope w a
  have h₂ := phase_slope w b
  have h₃ := phase_neg_ne w a
  rw [← ha] at h₁ h₃
  rw [← hb] at h₂
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simpa [planeSum,slope] using h₁
  · simp [planeTwist,slope,hz,derivative_mul] at h₂
    unfold slope
    linear_combination h₂
  · simpa [planeSum] using h₃

theorem phase_center (hz : pencil w 0 0 = 0)
    (ha : planeSum w = phase w a) (hb : planeTwist w = phase w b) :
    let n := w.length + w.count true
    n%3 ≠ 0 ∧ 3*(a+b) = 2*n + n%3 := by
  obtain ⟨hs,ht,hu⟩ := phase_jets hz ha hb
  have h₁ := Ray.jet_pencil w 1 0
  have h₂ := Ray.jet_pencil w 2 0
  unfold Ray.Jet at h₁ h₂
  generalize w.length + w.count true = n at *
  simp [Ray.potential] at h₁ h₂
  dsimp only
  split_ifs at h₁ h₂
  · omega
  · rw [h₂,add_zero] at hu
    have hc : (3*((a : ℤ)+b) - (2*n+2)) * eval (-1) (pencil w 1 0) = 0 := by
      linear_combination 3*hs + 3*ht - 2*h₁ + (3*(b : ℤ)-3*a-3)*h₂
    have := (mul_eq_zero.mp hc).resolve_right hu
    omega
  · rw [h₁,zero_add] at hu
    have hc : (3*((a : ℤ)+b) - (2*n+1)) * eval (-1) (pencil w 2 0) = 0 := by
      linear_combination 3*hs - 3*ht - 2*h₂ + (3*(b : ℤ)-3*a)*h₁
    have := (mul_eq_zero.mp hc).resolve_right hu
    omega
  · simp [h₁,h₂] at hu

end
end Burau4.Compass
