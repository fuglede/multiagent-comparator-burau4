import Proofs.CompassIncidenceMoment

/-! The norm of the transverse pair recovers the first-coordinate width. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix NormalizedReflectionFrame

def sq (y : R) := y * invert y
def balance (p : Coord) := 1 - (sq p.1 + Sides.S * sq p.2)

theorem balance_turn (i : ℤ) (p : Coord) : balance (turn i p) = balance p := by
  have ht : (T i : R)*T (-i)=1 := by rw [← T_add,add_neg_cancel,T_zero]
  simp only [balance,sq,turn,map_mul,invert_T]
  linear_combination (-p.1*invert p.1)*ht

theorem balance_mirror (p : Coord) : balance (mirror p) = balance p := by
  have he : B 0 = Sides.S * invert (C' 0) := by simp [B,C']
  have hb : Sides.S * invert (C' 0) * C' 0 = 1-P*P := by
    rw [← he,bc,sub_self,T_zero,mul_one,J]
  simp only [balance,sq,mirror,he,map_add,map_mul,map_neg,bar_S,bar_P,show invert (invert (C' 0)) = C' 0 by simp [C']]
  linear_combination (-p.1*invert p.1-Sides.S*p.2*invert p.2)*hb

private theorem commutes (f : R) : twist (invert f) = invert (twist f) := by
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    have hc : LaurentPolynomial.C a = (a : R) := by simp
    simp [hc]
  | h_add h g => rw [map_add,map_add,map_add,map_add,h,g]
  | h_C_mul_T n a ih =>
    rw [T_add,← mul_assoc,map_mul,map_mul,ih]
    conv_rhs => rw [map_mul,map_mul]
    simp [xt,xu]
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg,T_add,← mul_assoc,map_mul,map_mul,ih]
    conv_rhs => rw [map_mul,map_mul]
    simp [xt,xu]

theorem balance_vec (x : F2) : balance (vec x) = sq (X x 0 0) := by
  have h := (form_det x).1
  change MatrixAnisotropyBridge.adj invert.toRingEquiv (folded x).val *
    form * (folded x).val = form at h
  have e := congrArg (fun Z : M => Z 0 0) h
  simp [form,MatrixAnisotropyBridge.adj,Matrix.mul_apply,Fin.sum_univ_three] at e
  have g := congrArg twist e
  have he : twist LaurentNorm.s = Sides.S := by change twist (T 1 + T (-1)) = _; rw [map_add,xt,xu]; rfl
  simp only [map_add,map_mul,map_one,commutes,he] at g
  simp only [balance,vec,sq,X,Matrix.map_apply]
  linear_combination -g



theorem sq_ends {x : R} (h : x ≠ 0) : Ends (sq x) (width x) (width x) := by
  obtain ⟨i,j,e,_⟩ := finite_ends h
  have ei : invert (invert x) = x := by ext i; simp [invert_apply]
  have v : Ends (invert x) j i := ⟨e.lo,by rw [ei,e.hi]⟩
  rw [(measure e).2.1,add_comm i j]
  convert e.mul v using 1 <;> first | rfl | omega

theorem high_sq (x : R) : high (sq x) = width x := by
  by_cases hx : x=0
  · simp [hx,high,sq,width]
  · exact (measure (sq_ends hx)).1

theorem line_width {p : Coord} (h : onLine p) (hn : p ≠ 0) :
    high (balance p) = width p.2 + 1 := by
  have e : p.1 = -p.2 := eq_neg_of_add_eq_zero_left h
  have u : p.2 ≠ 0 := by
    intro hz
    exact hn (Prod.ext (by rw [e,hz,neg_zero]; rfl) hz)
  have he : balance p = 1 + -(sq p.2*(1+Sides.S)) := by
    simp only [balance,e,sq,map_neg]
    ring
  have s : Ends Sides.S 1 1 :=
    (ends_T 1).neg.add (ends_T (-1)).neg (by decide) (by decide)
  have t : Ends (1+Sides.S) 1 1 := ends_one.add s (by decide) (by decide)
  have g := ((sq_ends u).mul t).neg
  have hh : 0 ≤ width p.2 := by
    have := (measure (sq_ends u)).2.2.2
    omega
  rw [he,(measure (ends_one.add g (by omega) (by omega))).1]
  omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
