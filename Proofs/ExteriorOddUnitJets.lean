module

public import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

public section

/-! First-order composition and the four-interval cancellation bound. -/

namespace Burau4.ExteriorOddUnitJets

structure Jet where
  orientation : ℤ
  height : ℤ
  count : ℤ
  scalar : ℤ
  upperHeight : ℤ
  upperCount : ℤ

@[expose] def compose (outer inner : Jet) : Jet :=
  let area := outer.height*inner.count - outer.count*inner.height
  let innerWeight := area - 2*outer.orientation*outer.scalar
  ⟨outer.orientation*inner.orientation,
   outer.height + outer.orientation*inner.height,
   outer.count + outer.orientation*inner.count,
   outer.scalar + inner.scalar - outer.orientation*area,
   outer.upperHeight + outer.orientation*inner.upperHeight
     + innerWeight*inner.height + inner.scalar*outer.height,
   outer.upperCount + outer.orientation*inner.upperCount
     + innerWeight*inner.count + inner.scalar*outer.count⟩

@[expose] def evenInterval (a p : ℤ) : Jet :=
  ⟨1, a, 1, 2*p+1-a, (2*p+1)*a, a-p⟩

@[expose] def oddInterval (b q : ℤ) : Jet :=
  ⟨-1, b, 0, 2*q+2, (2*q+2)*b, 3*q⟩

theorem even_then_odd (b D p q : ℤ) :
    compose (oddInterval b q) (evenInterval (b+D) p) =
      ⟨-1, -D, -1, 2*(p+q)+3-D,
       3*(2*q+2)*b + (2*(2*q+2)-(2*p+1))*D, 7*q+p+4-D⟩ := by
  simp [compose, oddInterval, evenInterval]
  repeat' apply And.intro
  all_goals ring

theorem balanced_upper (b c D p₁ q₁ p₂ q₂ : ℤ)
    (hD : D = p₁+q₁+p₂+q₂+3) :
    let first := compose (oddInterval b q₁) (evenInterval (b+D) p₁)
    let second := compose (oddInterval c q₂) (evenInterval (c+D) p₂)
    let total := compose second first
    total.upperCount = 6*(q₂-q₁) ∧
      (q₁ = q₂ → total.upperHeight = 3*((2*q₁+2)*(c-b) - (p₂-p₁)*D)) := by
  dsimp only
  rw [even_then_odd, even_then_odd]
  subst D
  constructor
  · simp [compose]
    ring
  · intro heq
    subst q₂
    simp [compose]
    ring

theorem tie_incompatible_with_zero_upper (p₁ p₂ q D gap : ℤ)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq : 0 ≤ q)
    (hD : D = p₁+p₂+2*q+3)
    (hzero : (2*q+2)*gap = (p₂-p₁)*D)
    (htie : gap = 3*D-1 ∨ gap = -(3*D-1)) : False := by
  let β := 2*q+2
  have hpos : 0 < β := by dsimp [β]; omega
  have hsmall : β < D := by dsimp [β]; omega
  change β*gap = (p₂-p₁)*D at hzero
  have hdvd : D ∣ β := by
    rcases htie with hgap | hgap
    · refine ⟨3*β-(p₂-p₁), ?_⟩
      calc
        β = 3*β*D - β*gap := by rw [hgap]; ring
        _ = D*(3*β-(p₂-p₁)) := by rw [hzero]; ring
    · refine ⟨3*β+(p₂-p₁), ?_⟩
      calc
        β = 3*β*D + β*gap := by rw [hgap]; ring
        _ = D*(3*β+(p₂-p₁)) := by rw [hzero]; ring
  exact (not_le_of_gt hsmall) (Int.le_of_dvd hpos hdvd)

end Burau4.ExteriorOddUnitJets
