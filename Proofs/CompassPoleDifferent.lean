import Proofs.CompassPolePairs

/-! Handle the two possible residues of the first key when the second key has opposite sign. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem key_one {i j k l : ℤ} (hi : 2 ≤ i%6) (hi' : key i%3=1) (hk : k%6≠0)
    (e : key i = -key j) (h : (digit i k+digit j l)%6=0) : False := by
  have t := key_residue i
  have u := key_residue j
  have a : i%6=2 ∨ i%6=5 := by split_ifs at t <;> omega
  have b : j%6<2 := by split_ifs at u <;> omega
  have z : digit j l = 0 := by unfold digit; split_ifs <;> omega
  rw [z,add_zero] at h
  unfold digit at h
  split_ifs at h <;> omega

theorem middle_digit {i : ℤ} (a : i%6=3 ∨ i%6=4) (k : ℤ) :
    digit i k = if i%6=3 then -2*k else 2*k := by
  rcases a with a|a <;> simp [digit,a]

theorem key_zero {i j k l : ℤ} (a : i%6=3 ∨ i%6=4) (b : j%6=3 ∨ j%6=4)
    (hk : k%6≠0) (e : parity k=1) (f : parity l=1) (p : (k-l)%3=0)
    (h : (digit i k+digit j l)%6=0) :
    i%6+j%6=7 ∧ (k%6=2 ∨ k%6=4) ∧ k%6=l%6 := by
  have ht : k%2=0 ∧ l%2=0 := by unfold parity at e f; split_ifs at *; omega
  rw [middle_digit a,middle_digit b] at h
  split_ifs at h <;> omega

theorem different_keys {i j k l : ℤ} (hi : 2 ≤ i%6) (hk : k%6≠0)
    (e : key i = -key j) (u : parity k=1) (v : parity l=1)
    (p : k*penalty i + l*penalty j=0) (h : (digit i k+digit j l)%6=0) :
    (i%6=3 ∨ i%6=4) ∧ i%6+j%6=7 ∧ (k%6=2 ∨ k%6=4) ∧ k%6=l%6 := by
  have t := key_residue i
  have g := key_residue j
  have hn : key i%3≠1 := fun ht => key_one hi ht hk e h
  have ha : key i%3=0 ∧ (i%6=3 ∨ i%6=4) := by split_ifs at t <;> omega
  have hb : j%6=3 ∨ j%6=4 := by split_ifs at g <;> omega
  refine ⟨ha.2,key_zero ha.2 hb hk u v ?_ h⟩
  have r := odd_sum (by omega) (by omega) e p
  have : 3 ∣ (k+l)*key i := dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero ha.1) _
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
