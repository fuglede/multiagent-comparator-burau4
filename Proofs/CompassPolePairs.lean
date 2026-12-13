import Proofs.CompassPoleThirdTurn

/-! The integer restrictions leave just one possible mismatch of depths at an external label. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def digit (i k : ℤ) := if i%6=2 then k else if i%6=5 then -k else
    if i%6=3 then -2*k else if i%6=4 then 2*k else 0

theorem shift_eq (i k : ℤ) : shift i k = digit i k := by
  unfold shift rate weight3 digit
  rcases (crossing i).tag with e|e <;> rw [e] <;> split_ifs <;> omega

theorem key_residue (i : ℤ) : key i%3 = if i%6<2 then 2 else
    if i%6=2 ∨ i%6=5 then 1 else 0 := by
  rw [key_eq]; split_ifs <;> omega

theorem same_key {i j : ℤ} (h : key i = key j) : j=i ∨ j=1-i := by
  rw [key_eq,key_eq] at h; split_ifs at h <;> omega

theorem odd_digit {k : ℤ} (h : parity k= -1) (i : ℤ) :
    digit i k%2=1 ↔ i%6=2 ∨ i%6=5 := by
  unfold parity at h
  unfold digit
  split_ifs at * <;> omega

theorem odd_keys {i j k l : ℤ} (hi : 2 ≤ i%6) (hk : parity k= -1) (hl : parity l= -1)
    (e : j/2=i/2 ∨ j/2= -(i/2)) (h : (digit i k+digit j l)%6=0) :
    j=i ∨ j=1-i := by
  have := odd_digit hk i
  have := odd_digit hl j
  omega

theorem penalty_key (i : ℤ) : penalty i = (key i+1)*key i := by
  rw [key_eq,penalty]; split <;> ring

theorem odd_sum {i j k l : ℤ} (hi : i ≠ 0) (ho : i ≠ 1)
    (h : key i = -key j) (p : k*penalty i + l*penalty j=0) :
    (k+l)*key i+(k-l) = 0 := by
  have hn := ne_of_gt (costs hi ho).pos
  rw [penalty_key] at hn
  rw [penalty_key,penalty_key,show key j= -key i by omega] at p
  apply mul_right_cancel₀ (right_ne_zero_of_mul hn)
  linear_combination p

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
