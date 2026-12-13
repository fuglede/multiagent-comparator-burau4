import Proofs.CompassMatchQuadratic

/-! The two projected equations along a ray reduce to quadratics in X^(6i) after removing their common factors. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


theorem packet_growth (n c t i : ℕ) (A B : PM) :
    packet (n+t) (c+i) A B = lift t (lift n A + lift i (lift (n+c) B)) := by
  rw [packet,lift_sum,lift_swap,lift_swap,lift_swap,add_comm t n,
    show n+t+(c+i) = t+i+(n+c) by omega]

theorem lift_eq_iff (n : ℕ) (A B : PM) : lift n A = lift n B ↔ A = B :=
  (smul_right_injective PM (pow_ne_zero n (X_ne_zero (R := ℤ)))).eq_iff

theorem movement (g e : Bool) (n b c m a i : ℕ) (A B C D : PM) :
    packet (n+i+cost g e (b+i)) (c+i) A B = packet (m+toll g i) (a+i) C D ↔
      moving g e (lift (n+cost g e b) A) (lift (n+cost g e b+c) B)
        (lift m C) (lift (m+a) D) (X^i) := by
  rw [show n+i+cost g e (b+i) = n+cost g e b + (i+cost g e i) by
      cases g <;> cases e <;> simp [cost] <;> omega,
    packet_growth,packet_growth]
  cases g <;> cases e <;> simp [cost,toll] <;>
    first | rw [lift_eq_iff]; rfl | rw [lift_add i i,lift_eq_iff]; rfl

namespace Frame

variable (f : Frame) (a b c m : ℕ)

def motion (e : Bool) :=
  let n := f.distance a + cost f.g e (6*b)
  let t := sign (f.word a b c).length
  moving f.g e (lift n (part f.g e * f.right (!f.g))) (lift (n+6*c) (part f.g e * f.right f.g))
    (lift m (t • (part f.g e * f.left f.g))) (lift (m+6*a) (t • (part f.g e * f.left (!f.g))))

theorem motion_iff (i : ℕ) (e : Bool) :
    f.splitR (a+i) (b+i) (c+i) e =
      sign (f.word a b c).length • f.splitL (m+toll f.g (6*i)) (a+i) e ↔
      f.motion a b c m e (X^(6*i)) := by
  rw [splitR,splitL,sign,signed_packet,show f.distance (a+i) = f.distance a + 6*i by
    unfold distance; omega,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  exact movement _ _ _ _ _ _ _ _ _ _ _ _

end Frame

end
end Burau4.Compass.Match
