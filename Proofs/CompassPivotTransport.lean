import Proofs.CompassPivotInvariants

/-! Line transport and corner zeros are unchanged. The moment changes exactly by the change in Q count. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

variable {a b : Bool} {u v : List Bool}

theorem EquivAt.corner_iff (h : EquivAt a b u v) : pencil u 0 0 = 0 ↔ pencil v 0 0 = 0 := by
  have he := h.corner
  exact ⟨fun hz => (mul_eq_zero.mp (he.symm.trans (by rw [hz,mul_zero]))).resolve_left (unit_ne _),
    fun hz => (mul_eq_zero.mp (he.trans (by rw [hz,mul_zero]))).resolve_left (unit_ne _)⟩

theorem unit_rating (w : List Bool) : Match.rating (unit w) = 1 := by
  rw [unit,phase,Match.rating_mul,Match.rating_pow,mul_one]
  exact Match.sign_rating _

theorem EquivAt.pairing (h : EquivAt a b u v) (d e : Bool) :
    Match.pairing e (pencil u * OpenSlot.vec d) = Match.pairing e (pencil v * OpenSlot.vec d) := by
  have he := congrArg Match.rating (h.overlap d e)
  rw [Match.rating_mul,Match.rating_mul,unit_rating,unit_rating,one_mul,one_mul] at he
  exact he

theorem EquivAt.sends_iff (h : EquivAt a b u v) (d e : Bool) :
    Match.sends u d e ↔ Match.sends v d e := by
  rw [Match.sends_iff,Match.sends_iff,Match.off_iff (Match.norm_word _),
    Match.off_iff (Match.norm_word _),h.pairing]

theorem EquivAt.returns (h : EquivAt a b u v) (d : Bool) :
    OpenSlot.Carries u d ↔ OpenSlot.Carries v d := by
  have he := h.sends_iff d true
  rw [Match.sends_iff,Match.sends_iff] at he
  exact he

theorem jet (u v : List Bool) :
    (-1 : ℤ)^u.length * (-1)^v.length * eval 1 (derivative (unit v * link u)) =
    moment u + (v.count false : ℤ) := by
  have hs (l : List Bool) : ((-1 : ℤ)^l.length)^2 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
  rw [unit,derivative_mul,eval_add,eval_mul,eval_mul,phase_one,link_one,moment]
  linear_combination ((-1 : ℤ)^v.length * eval 1 (derivative (phase v (v.count false)))) *
      hs u + ((-1 : ℤ)^u.length * eval 1 (derivative (link u))) * hs v +
      phase_deriv v (v.count false)

theorem EquivAt.moment_eq (h : EquivAt a b u v) :
    moment u - u.count false = moment v - v.count false := by
  have hh := jet u v
  rw [h.link_eq,mul_comm ((-1 : ℤ)^u.length),jet] at hh
  omega

end
end Burau4.Compass.Pivot
