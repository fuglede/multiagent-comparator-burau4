import Proofs.ReflectionSupport
import Proofs.NormalizedReflectionFrame

/-! Exact Laurent endpoints for reduced products of the conjugates A^i T A^(-i).
The two endpoint tables have additive row and column offsets. At a join the
two competing paths differ by the difference of the adjacent indices. -/
namespace Burau4.TurnDegrees
open LaurentPolynomial ReflectionSupport NormalizedReflectionFrame
noncomputable section

structure Ends (p : R) (h l : ℤ) : Prop where
  hi : p.degree = (h : WithBot ℤ)
  lo : (invert p).degree = (l : WithBot ℤ)

variable {x y : R} {h l u v : ℤ}

theorem Ends.mul (a : Ends x h l) (b : Ends y u v) : Ends (x*y) (h+u) (l+v) := by
  constructor <;> simp only [map_mul, degree_mul, a.hi, b.hi, a.lo, b.lo, WithBot.coe_add]

theorem Ends.neg (a : Ends x h l) : Ends (-x) h l := by
  constructor <;> simp only [map_neg, degree_eq, AddMonoidAlgebra.supDegree_neg] <;>
    rw [← degree_eq] <;> first | exact a.hi | exact a.lo

theorem deg_add (a : x.degree = (h : WithBot ℤ)) (b : y.degree = (u : WithBot ℤ))
    (hne : h ≠ u) : (x+y).degree = ((max h u : ℤ) : WithBot ℤ) := by
  rcases lt_or_gt_of_ne hne with e|e
  · rw [max_eq_right e.le, ← b]
    have he : x.degree < y.degree := by rw [a,b,WithBot.coe_lt_coe]; exact e
    simp only [degree_eq] at he ⊢
    exact AddMonoidAlgebra.supDegree_add_eq_right he
  · rw [max_eq_left e.le, ← a]
    have he : y.degree < x.degree := by rw [a,b,WithBot.coe_lt_coe]; exact e
    simp only [degree_eq] at he ⊢
    exact AddMonoidAlgebra.supDegree_add_eq_left he

theorem Ends.add (a : Ends x h l) (b : Ends y u v) (hh : h ≠ u) (hl : l ≠ v) :
    Ends (x+y) (max h u) (max l v) :=
  ⟨deg_add a.hi b.hi hh, by rw [map_add]; exact deg_add a.lo b.lo hl⟩

theorem Ends.bound (a : Ends x h l) (b : Ends y u v) {z : R} {i j : ℤ}
    (c : Ends z i j) (e : x = y + z) : h ≤ max u i ∧ l ≤ max v j := by
  have hh := degree_add_le y z
  have hl := degree_add_le (invert y) (invert z)
  rw [← e, a.hi, b.hi, c.hi, ← WithBot.coe_max, WithBot.coe_le_coe] at hh
  rw [← map_add, ← e, a.lo, b.lo, c.lo, ← WithBot.coe_max, WithBot.coe_le_coe] at hl
  exact ⟨hh,hl⟩

theorem ends_T (n : ℤ) : Ends (T n) n (-n) :=
  ⟨degree_T n, by rw [invert_T, degree_T]⟩

theorem ends_one : Ends 1 0 0 := by simpa using ends_T 0

def A : Mˣ := folded (FreeGroup.of false)
def E : Mˣ := swap * folded (FreeGroup.of true)
def atom (k : ℤ) : Mˣ := A ^ k * E * A ^ (-k)

theorem E_val : E.val =
    !![1,0,0; 0,LaurentNorm.s-1,LaurentNorm.s*(1-T (-1)); 0,1-t,-(LaurentNorm.s-1)] := by
  unfold E
  rw [folded, FreeGroup.lift_apply_of]
  change ((swap * (swap * _))).val = _
  rw [← mul_assoc, swap_square, one_mul]
  rfl

structure Plane (X : Mˣ) (i j H L : ℤ) : Prop where
  shape : X.val = !![1,0,0; 0,X.val 1 1,X.val 1 2; 0,X.val 2 1,X.val 2 2]
  high : 0 < H
  low : 0 < L
  d : Ends (X.val 1 1) H L
  b : Ends (X.val 1 2) (H+j) (L+1-j)
  c : Ends (X.val 2 1) (H-i) (L-1+i)
  e : Ends (X.val 2 2) (H-i+j) (L+i-j)

theorem Plane.join {X Y : Mˣ} {i j k m H L P Q : ℤ}
    (a : Plane X i j H L) (b : Plane Y k m P Q) (hne : j ≠ k) :
    Plane (X*Y) i m (H+P+max 0 (j-k)) (L+Q+max 0 (k-j)) := by
  have he : (X*Y).val = !![1,0,0;
    0,X.val 1 1*Y.val 1 1+X.val 1 2*Y.val 2 1,X.val 1 1*Y.val 1 2+X.val 1 2*Y.val 2 2;
    0,X.val 2 1*Y.val 1 1+X.val 2 2*Y.val 2 1,X.val 2 1*Y.val 1 2+X.val 2 2*Y.val 2 2] := by
    rw [Units.val_mul]
    conv_lhs => rw [a.shape,b.shape]
    simp
  have h₁ := a.high
  have h₂ := b.high
  have l₁ := a.low
  have l₂ := b.low
  constructor
  · rw [he]; rfl
  · omega
  · omega
  · rw [he]
    convert (a.d.mul b.d).add (a.b.mul b.c) (by omega) (by omega) using 1 <;> first | rfl | omega
  · rw [he]
    convert (a.d.mul b.b).add (a.b.mul b.e) (by omega) (by omega) using 1 <;> first | rfl | omega
  · rw [he]
    convert (a.c.mul b.d).add (a.e.mul b.c) (by omega) (by omega) using 1 <;> first | rfl | omega
  · rw [he]
    convert (a.c.mul b.b).add (a.e.mul b.e) (by omega) (by omega) using 1 <;> first | rfl | omega

theorem A_power (n : ℤ) :
    ∃ x y : R, (A^n).val = !![x,0,0;0,y,0;0,0,1] ∧ Ends x (-n) n ∧ Ends y n (-n) := by
  have ha : A.val = !![-T (-1),0,0;0,-t,0;0,0,1] := by
    rw [A, folded, FreeGroup.lift_apply_of]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hi : A⁻¹.val = !![-t,0,0;0,-T (-1),0;0,0,1] := by
    rw [A, folded, FreeGroup.lift_apply_of]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  induction n using Int.induction_on with
  | zero => exact ⟨1,1,by simp; ext i j; fin_cases i <;> fin_cases j <;> rfl,ends_one,ends_one⟩
  | succ n ih =>
    obtain ⟨x,y,h,hx,hy⟩ := ih
    refine ⟨x * -T (-1),y * -t,?_,?_,?_⟩
    · rw [zpow_add,zpow_one,Units.val_mul,h,ha]; simp
    · convert hx.mul (ends_T (-1)).neg using 1 <;> omega
    · convert hy.mul (ends_T 1).neg using 1 <;> first | rfl | omega
  | pred n ih =>
    obtain ⟨x,y,h,hx,hy⟩ := ih
    refine ⟨x * -t,y * -T (-1),?_,?_,?_⟩
    · rw [sub_eq_add_neg,zpow_add,zpow_neg_one,Units.val_mul,h,hi]; simp
    · convert hx.mul (ends_T 1).neg using 1 <;> first | rfl | omega
    · convert hy.mul (ends_T (-1)).neg using 1 <;> omega

theorem atom_plane (n : ℤ) : Plane (atom n) n n 1 1 := by
  obtain ⟨x,y,h,hx,hy⟩ := A_power n
  obtain ⟨z,w,k,hz,hw⟩ := A_power (-n)
  have ex : x*z=1 := by
    have e := congrArg (fun U : Mˣ => U.val 0 0) (show A ^ n * A ^ (-n) = 1 by rw [← zpow_add]; simp)
    simp only [Units.val_mul,h,k] at e
    simpa using e
  have hs : Ends LaurentNorm.s 1 1 := (ends_T 1).add (ends_T (-1)) (by decide) (by decide)
  have hp : Ends (LaurentNorm.s-1) 1 1 := by
    rw [sub_eq_add_neg]
    exact hs.add ends_one.neg (by decide) (by decide)
  have hq : Ends (1-t) 1 0 := by
    rw [sub_eq_add_neg]
    exact ends_one.add (ends_T 1).neg (by decide) (by decide)
  have hr : Ends (1-T (-1)) 0 1 := by
    rw [sub_eq_add_neg]
    exact ends_one.add (ends_T (-1)).neg (by decide) (by decide)
  unfold atom
  constructor <;> try decide
  all_goals simp only [Units.val_mul,h,k,E_val]
  all_goals simp [ex]
  · convert (hy.mul hp).mul hw using 1 <;> omega
  · convert hy.mul (hs.mul hr) using 1 <;> omega
  · convert hq.mul hw using 1 <;> first | rfl | omega
  · simpa using hp.neg

end
end Burau4.TurnDegrees
