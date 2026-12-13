import Proofs.CompassSignalAlignment

/-! In stair coordinates, the linear constraints have factors of steps one, two and three. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

def poly : List ℤ → R
  | [] => 0
  | i::p => (i : R) + T 1 * poly p

theorem poly_ascent (p : List ℤ) : poly p = signal (ascent p) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [poly,ih]
    rfl

theorem stairs_poly (p : List ℤ) :
    delta * poly (stairs p) = (T 1 + 1) * poly p - 2 * (p.sum : R) := by
  induction p with
  | nil => simp [stairs,poly]
  | cons i p ih =>
    rw [stairs,poly,poly,List.sum_cons,Int.cast_add,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,mul_add,mul_left_comm delta,ih,delta]
    ring

def factors : R := (T 1 - 1) * (T 1^2 - 1) * (T 1^3 - 1)

theorem factors_eq : delta * factors = (T 1 + 1)*mask := by
  unfold factors mask delta cyclo
  ring

private theorem same_sum {p q : List ℤ}
    (h : factors ∣ poly (stairs p) - poly (stairs q)) : p.sum = q.sum := by
  obtain ⟨f,hf⟩ := h
  have he := congrArg (delta * ·) hf
  rw [mul_sub,stairs_poly,stairs_poly,← mul_assoc,factors_eq] at he
  let ev : R →+* ℤ := eval₂ (RingHom.id _) (-1 : ℤˣ)
  have ht : ev (T 1) = -1 := by unfold ev; rw [eval₂_T,zpow_one]; rfl
  have hh := congrArg ev he
  simp only [map_sub,map_mul,map_add,ht,map_one,neg_add_cancel,zero_mul, map_intCast,Int.cast_id,map_ofNat] at hh
  omega

theorem factors_ne : T 1 + 1 ≠ (0 : R) := by
  intro h
  have he := congrArg (mom 0) h
  simp [mom_t,m_zero] at he

theorem stats_iff {p q : List ℤ} :
    stats p = stats q ↔ factors ∣ poly (stairs p) - poly (stairs q) := by
  have hm : stats p = stats q ↔ mask ∣ poly p - poly q := by
    rw [poly_ascent,poly_ascent,← count_iff]; rfl
  have he (hs : p.sum = q.sum) :
      factors ∣ poly (stairs p) - poly (stairs q) ↔ mask ∣ poly p - poly q := by
    rw [← mul_dvd_mul_iff_left delta_ne,factors_eq,mul_sub,stairs_poly,stairs_poly,
      hs,sub_sub_sub_cancel_right,← mul_sub,mul_dvd_mul_iff_left factors_ne]
  constructor
  · intro h
    have hs : p.sum = q.sum := by rw [← stats_sum,← stats_sum,h]
    exact (he hs).mpr (hm.mp h)
  · exact fun h => hm.mpr ((he (same_sum h)).mp h)

end
end Burau4.Compass.Signal
