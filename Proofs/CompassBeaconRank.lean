import Proofs.CompassBeaconTravel

/-! A determinant-one matrix differing from the identity by rank at most one has trace three. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {g : F2} {s : R}

theorem rank_det (s : R) (u v : Vec) :
    (s • (1:M)+vecMulVec u v).det=s^3+s^2*(v ⬝ᵥ u) := by
  simp [det_fin_three,vecMulVec_apply,dotProduct,Fin.sum_univ_three]
  ring

theorem rank_trace {A : M} (h : A.det=1) (p : s≠0) (u v : Vec)
    (a : s • A=s • (1:M)+vecMulVec u v) : A.trace=3 := by
  have t := congrArg Matrix.det a
  rw [det_smul,h,Fintype.card_fin,mul_one,rank_det] at t
  have z : v ⬝ᵥ u=0 :=
    (mul_eq_zero.mp (add_left_cancel (show s^3+s^2*(v ⬝ᵥ u)=s^3+0 by rw [← t,add_zero]))).resolve_left
      (pow_ne_zero _ p)
  have w := congrArg Matrix.trace a
  rw [trace_smul,trace_add,trace_smul,trace_vecMulVec,dotProduct_comm,z,add_zero,
    smul_eq_mul,smul_eq_mul] at w
  rw [mul_left_cancel₀ p w,trace_fin_three]
  simp
  norm_num

theorem rank_trivial (p : s≠0) (u : Vec)
    (h : ∀ v, ∃ a : R, s • (X g *ᵥ v-v)=a • u) : X g=X 1 := by
  choose b w using h
  let v : Vec := fun j => b (Pi.single j 1)
  have r : s • X g=s • (1:M)+vecMulVec u v := by
    apply Matrix.ext
    intro i j
    have e := w (Pi.single j 1)
    rw [mulVec_single_one] at e
    have t := congrFun e i
    simp [v,Matrix.one_apply,Pi.single_apply,vecMulVec_apply] at t ⊢
    split_ifs at * <;> linear_combination t
  rw [folded_eq,map_one]
  exact trace_test g (rank_trace (det_X g) p u v r)



theorem Travel.fixed_line {x y z : F2} {k : ℤ} (a : Travel x y g k)
    (e : ∀ v, read z (move g k v)=read z v) : X g=X 1 := by
  have t := a.still z e
  subst k
  apply rank_trivial (mul_ne_zero (link_ne z y) base_ne)
    (link z y • point x-link z x • point y)
  intro v
  obtain ⟨p,q,h⟩ := a.plane v
  have l := congrArg (read z) h
  have w := e v
  simp only [read,dotProduct_smul,dotProduct_add,dotProduct_sub,smul_eq_mul] at l w
  rw [w,sub_self,mul_zero] at l
  have r : link z y*q= -(p*link z x) := by
    change 0=p*link z x+q*link z y at l
    rw [mul_comm]; exact eq_neg_of_add_eq_zero_right l.symm
  refine ⟨p,?_⟩
  rw [← move_zero,← smul_smul,h,smul_add,smul_sub,smul_smul,smul_smul,
    smul_smul,smul_smul,r,neg_smul,mul_comm (link z y),sub_eq_add_neg]
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
