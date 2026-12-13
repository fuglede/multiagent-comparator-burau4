import Proofs.CompassPoleScan

/-! Two outside levels can contribute only through a parity-matched pair. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def Together (n d m f k l r s e M b : ℤ) : Prop :=
  (parity k = 1 ∧ parity l = 1 ∧ n*r*e + m*s = 0) ∨
  (parity k = -1 ∧ parity l = -1 ∧ m = e*n ∧
    EqualSize (r+s+2*M) (4*(d-e*f+2*b)))

theorem options {n d m f k l r s e M b : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (he : e = 1 ∨ e = -1)
    (h : viable (join (join (block n d (parity k) r) (insideData e M b))
      (block m f (parity l) s))) : Together n d m f k l r s e M b := by
  obtain ⟨u,v⟩ := h
  simp only [join,block,insideData] at u v
  rcases signs k with hk|hk <;> rcases signs l with hl|hl <;> rw [hk,hl] at u v
  · left
    refine ⟨hk,hl,?_⟩
    rw [EqualSize] at v
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    rcases v with v|v
    · linear_combination v
    · linear_combination -v
  · exfalso; omega
  · exfalso; rcases he with rfl|rfl <;> omega
  · have eq : m = e*n := by rcases he with rfl|rfl <;> omega
    right
    refine ⟨hk,hl,eq,?_⟩
    have ep : -4*(-1-1)*n*(n+d)*e * (-1) +
        2*(2*(n+d)*(-1-1)+(-1)*(4*b))*(-m*(1- -1)) + (-1*e)*(-4*(-1-1)*m*(m+f)) =
        2*m*(4*(d-e*f+2*b)) := by rw [eq]; rcases he with rfl|rfl <;> ring
    simp only [mul_zero,add_zero] at v
    rw [ep] at v
    have hc : 2*m ≠ 0 := mul_ne_zero (by decide) hm
    rcases v with v|v
    · right
      apply mul_left_cancel₀ hc
      linear_combination v + (2*r+4*M+4*s-2)*eq
    · left
      apply mul_left_cancel₀ hc
      linear_combination -v + (2*r+4*M+4*s-2)*eq

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
