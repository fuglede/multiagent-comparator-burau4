import Proofs.CompassPoleBlank

/-! A rigidity inequality for three levels at the two real specializations. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def spanN (i : ℤ) := |i/2|

def Costs (i : ℤ) := 1 ≤ spanN i ∧ 4*(spanN i)^2-2*spanN i ≤ penalty i ∧
    penalty i ≤ 4*(spanN i)^2+2*spanN i

theorem costs {i : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) : Costs i := by
  let n := i/2
  have he : penalty i = 4*n^2 - 2*n ∨ penalty i = 4*n^2 + 2*n := by
    rcases (by omega : i = 2*n ∨ i = 2*n+1) with e|e
    · left; rw [e,penalty]; ring
    · right; rw [e,penalty]; ring
  change 1 ≤ |n| ∧ 4*|n|^2 - 2*|n| ≤ penalty i ∧ penalty i ≤ 4*|n|^2 + 2*|n|
  rw [sq_abs,abs_eq_max_neg]; omega

theorem Costs.pos {i : ℤ} (h : Costs i) : 0 < penalty i := by
  obtain ⟨a,b,_⟩ := h
  nlinarith

theorem Costs.order {i j : ℤ} (a : Costs i) (b : Costs j) (h : penalty i < penalty j) :
    spanN i ≤ spanN j := by
  by_contra! e
  have h₀ : spanN j + 1 ≤ spanN i := by omega
  have h₁ := mul_le_mul_of_nonneg_right h₀ (by have := b.1; omega : 0 ≤ spanN i + spanN j)
  nlinarith [a.2.1,b.2.2,b.1]

def Triangle (i j r : ℤ) := spanN i + spanN j = spanN r ∨
    spanN j + spanN r = spanN i ∨ spanN r + spanN i = spanN j

def Near (i : ℤ) := i= -2 ∨ i=3
def Far (i : ℤ) := i= -3 ∨ i=4

theorem triangle_cost {i j r : ℤ} (a : Costs i) (b : Costs j) (c : Costs r)
    (t : Triangle i j r) (e : penalty i+penalty j = penalty r) :
    Near i ∧ Near j ∧ Far r := by
  have ha := a.1
  have hb := b.1
  have hc := c.1
  have hu := a.order c (by have := b.pos; omega)
  have hv := b.order c (by have := a.pos; omega)
  have hh : spanN r = spanN i+spanN j := by unfold Triangle at t; omega
  have h := c.2.1
  rw [hh] at h
  have u := a.2.2
  have v := b.2.2
  have hn := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have hi : spanN i = 1 := by nlinarith
  have hj : spanN j = 1 := by nlinarith
  rw [hi] at u h; rw [hj] at v h
  have p : penalty i = 6 ∧ penalty j = 6 ∧ penalty r = 12 := by omega
  have shape (s : ℤ) (hs : penalty s = 6) : Near s := by
    have he : (s+2)*(s-3) = 0 := by unfold penalty at hs; linear_combination hs
    rw [mul_eq_zero] at he; unfold Near; omega
  refine ⟨shape i p.1,shape j p.2.1,?_⟩
  have he : (r+3)*(r-4) = 0 := by
    have hp := p.2.2; unfold penalty at hp; linear_combination hp
  rw [mul_eq_zero] at he; unfold Far; omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
