import Proofs.CompassPoleTriple

/-! Use both complex coordinates of the sixth-root value, with no modular reduction. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


abbrev Eis := Cusp.E
def ζ : Eisˣ := ⟨Cusp.s,1-Cusp.s,by decide,by decide⟩
def atSix : R →+* Eis := eval₂ (Int.castRingHom _) ζ

theorem at_pos : atSix (T 1) = Cusp.s := by rw [atSix,eval₂_T,zpow_one]; rfl
theorem at_neg : atSix (T (-1)) = 1-Cusp.s := by rw [atSix,eval₂_T,zpow_neg_one]; rfl

theorem at_bar (f : R) : atSix (invert f) = Cusp.conj (atSix f) := by
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    have hc : LaurentPolynomial.C a = (a : R) := by simp
    simp [hc]
  | h_add h g => rw [map_add,map_add,map_add,map_add,h,g]
  | h_C_mul_T n a ih =>
    rw [T_add,← mul_assoc,map_mul,map_mul,ih]
    conv_rhs => rw [map_mul,map_mul]
    rw [invert_T,at_pos,at_neg]; rfl
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg,T_add,← mul_assoc,map_mul,map_mul,ih]
    conv_rhs => rw [map_mul,map_mul]
    rw [invert_T,neg_neg,at_pos,at_neg,show Cusp.conj (1-Cusp.s) = Cusp.s by decide]

theorem exact_norm {p : Coord} (h : Reach p) : atSix (balance p) = 1 := by
  have hs : atSix (1+Sides.S) = 0 := by
    simp only [Sides.S,map_add,map_one,map_neg,at_pos,at_neg]; ring
  obtain ⟨f,e⟩ := norm_factor h
  have he := congrArg atSix e
  rw [map_sub,map_one,map_mul,hs,zero_mul,sub_eq_zero] at he
  exact he.symm

theorem unit_corner {x : F2} (h : accepts (vec x)) :
    atSix (X x 0 0) * Cusp.conj (atSix (X x 0 0)) = 1 := by
  have e := exact_norm ((accepts_iff _).mp h)
  rwa [balance_vec,sq,map_mul,at_bar] at e

theorem force_one {a : Eis} (h : a * Cusp.conj a = 1)
    (u : a.re % 3 = 1) (v : a.im % 3 = 0) : a = 1 := by
  have hh := congrArg QuadraticAlgebra.re h
  simp [Cusp.conj] at hh
  change _ = (1:ℤ) at hh
  have b : -1 ≤ a.im ∧ a.im ≤ 1 := by
    constructor <;> by_contra! h' <;> nlinarith [sq_nonneg (2*a.re+a.im)]
  have he : a.im = 0 := by omega
  rw [he] at hh
  have hb : -1 ≤ a.re ∧ a.re ≤ 1 := by constructor <;> by_contra! h' <;> nlinarith
  exact QuadraticAlgebra.ext (show a.re = 1 by omega) he

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
