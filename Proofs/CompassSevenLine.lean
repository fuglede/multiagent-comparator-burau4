import Proofs.CompassSevenFormula

/-! First moments and cube-root exponents leave one possible direction for a collision. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


variable {r a b c d e f r' a' b' c' d' e' f' : ℤ}

theorem Reads.line (h : Reads r a b c d e f r' a' b' c' d' e' f') :
    ∃ k : ℤ, r = r'+k ∧ a = a'-3*k ∧ b = b'+3*k ∧ c = c'-2*k ∧
      d = d'+3*k ∧ e = e'-3*k ∧ f = f'+k := by
  have hc : middle a b c d e = middle a' b' c' d' e' := by
    change -P^3+J*core a b c d e = -P^3+J*core a' b' c' d' e'
    rw [h.five]
  obtain ⟨h₁,h₂⟩ := extremes hc
  have h₃ := congrArg (mom 1) h.left
  have h₄ := congrArg (mom 1) h.right
  have h₅ := congrArg (mom 1) h.scaled
  rw [m1_six,m1_six] at h₃ h₄
  rw [m_scaled,m_scaled,h.left,add_left_inj] at h₅
  have h₆ := h.low
  refine ⟨r-r',?_⟩
  omega

def square (r a b c d e : ℤ) :=
  27*(r-e)^2 + 3*((r-a)^2+(d-e)^2+(b-c)^2) -
  9*((r-c)^2+(b-e)^2) - 8*((r-a+(c-e))^2+(r-e+(d-b))^2)

def inner (a b c d e : ℤ) :=
  27*(a-e)^2 - 9*((a-c)^2+(c-e)^2) - 8*(a-e+(d-b))^2

theorem m2_six (r a b c d e : ℤ) :
    mom 2 (stepSix r a b c d e) = square r a b c d e + 12 := by
  rw [six_eq,square]
  simp only [map_add,map_sub,j_mom,m2p3,m2p2,m2p1]
  ring

theorem m2_core (a b c d e : ℤ) :
    mom 2 (core a b c d e) = inner a b c d e + 18 := by
  rw [core_eq,inner]
  simp only [map_add,map_sub,j_mom,m2p3,m2p2]
  ring

end
end Burau4.Compass.Seven
