import Proofs.CompassCrestPath

/-! Spacing two is enough at every jump when backtracking does not increase the intervening power. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

/-- Keep the first two exponents and the difference between their levels.
A zero difference marks a single power. -/
inductive Spaced : ℤ → ℤ → ℤ → ℤ → F2 → Prop
  | start {i k : ℤ} (hi : i≠0) (ho : i≠1) (hk : 3 ≤ |k|) :
      Spaced i k k 0 (generator i k)
  | prepend {i j k l m r : ℤ} {x : F2} (tail : Spaced j l m r x)
      (hj : 2 ≤ |i-j|) (hk : 3 ≤ |k|)
      (back : i-j = -r → |r|=2 → (0<l ∧ m<0 ∨ l<0 ∧ 0<m) → |l| ≤ |m|) :
      Spaced i k l (i-j) (generator i k*x)

variable {i j k l r p : ℤ} {x : F2}

def Remembers (p r l : ℤ) := p=0 ∨
  (|r|=2 ∧ |l| ≤ |p| ∧ (0<p ↔ 0<power r l))

theorem remember (j r l : ℤ) (hl : 3 ≤ |l|) :
    Remembers (next j r l) r l := by
  unfold Remembers next limit
  simp only [power,abs_eq_max_neg] at *
  split_ifs <;> omega

theorem permitted (a : Remembers p r l) (hj : 2 ≤ |j|) (hl : 3 ≤ |l|)
    (back : j = -r → |r|=2 → (0<k ∧ l<0 ∨ k<0 ∧ 0<l) → |k| ≤ |l|) :
    Safe (flip r j) j.natAbs p (power j k) := by
  rcases a with h|⟨hr,ht,hs⟩
  · exact Safe.of_le (.inl h)
  by_cases h : flip r j = false ∨ 2 < j.natAbs
  · exact Safe.free h
  have e : j = -r := by
    simp only [flip,decide_eq_false_iff_not,ne_eq,not_not,abs_eq_max_neg] at h hj hr
    by_cases u : j<0 <;> by_cases v : r<0 <;> simp [u,v] at h <;> omega
  by_cases t : 0<k ∧ l<0 ∨ k<0 ∧ 0<l
  · exact Safe.of_le (.inr (by rw [abs_power]; exact (back e hr t).trans ht))
  simp only [Safe,Pass,power,abs_eq_max_neg] at hs hl hr ⊢
  split_ifs at hs ⊢ <;> omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
