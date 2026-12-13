import Proofs.CompassPoleLevels

/-! The odd alternative without an intervening factor forces small integer labels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def Short (i k j l : ℤ) := -2 ≤ i ∧ i ≤ 3 ∧ -2 ≤ j ∧ j ≤ 3 ∧
  i/2 = j/2 ∧ i ≠ j ∧ (k-l = 4 ∨ k-l = -4) ∧ (k+l=2 ∨ k+l= -2)

theorem short_of_odd {i j k l : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hne : j ≠ i)
    (h : k*penalty i+l*penalty j = 0) (he : j/2 = i/2)
    (hu : EqualSize (rate i k+rate j l+2*0) (4*(i%2-1*(j%2)+2*0))) :
    Short i k j l := by
  have a : (i%2=0 ∧ j%2=1) ∨ (i%2=1 ∧ j%2=0) := by omega
  have b : k-l=4 ∨ k-l= -4 := by
    unfold rate EqualSize at hu
    rcases a with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] at hu <;> omega
  have c : 2*(i/2)*(k+l) = 4 ∨ 2*(i/2)*(k+l) = -4 := by
    have hs : 2*(i/2)*(k+l) = k-l ∨ 2*(i/2)*(k+l) = l-k := by
      rw [convert_penalty,convert_penalty] at h
      simp only [rate,key,he] at h
      have hn : 2*(i/2) ≠ 0 := by omega
      rcases a with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] at h
      · left; apply mul_left_cancel₀ hn; linear_combination h
      · right; apply mul_left_cancel₀ hn; linear_combination h
    omega
  have e : i/2 = 1 ∨ i/2 = -1 := by
    have he : k+l = 2*((k+l)/2) := by omega
    rw [he] at c
    have hz : (i/2)*((k+l)/2) = 1 ∨ (i/2)*((k+l)/2) = -1 := by
      rcases c with c|c <;> ring_nf at c <;> omega
    rcases hz with h|h
    · exact Int.eq_one_or_neg_one_of_mul_eq_one h
    · exact Int.eq_one_or_neg_one_of_mul_eq_one (v := -((k+l)/2)) (by rw [mul_neg,h]; decide)
  unfold Short; rcases e with e|e <;> rw [e] at c <;> omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
