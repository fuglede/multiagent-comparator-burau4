import Proofs.CompassCenter

/-! The first moment of the complementary polynomial determines the deleted
run. No extremal coefficients or guesses of residues are needed. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

private theorem moment_sum (f : ℤ[X]) (k : ℕ) (hk : f.natDegree ≤ k) :
    eval 1 (derivative (reflect k f)) + eval 1 (derivative f) = k * eval 1 f := by
  refine Polynomial.induction_with_natDegree_le (fun p : ℤ[X] =>
    eval 1 (derivative (reflect k p)) + eval 1 (derivative p) = k * eval 1 p) k ?zero ?mon ?add f hk
  case zero => simp
  case mon =>
    intro n a _ hn
    rw [reflect_C_mul_X_pow,revAt_le hn,derivative_C_mul_X_pow,derivative_C_mul_X_pow]
    simp [Nat.cast_sub hn]
    ring
  case add =>
    intro f g _ _ hf hg
    rw [reflect_add,map_add,map_add,eval_add,eval_add,eval_add]
    linear_combination hf + hg

def atOnePoly : PM →+* ZM := (evalRingHom 1).mapMatrix

theorem atOnePoly_eigen (d : Bool) :
    atOnePoly (projector * step X d) = -atOnePoly projector := by
  have hU : atOnePoly projector = !![1,1,1; -1,-1,-1; 1,1,1] := by
    change projector.map (evalRingHom 1) = _
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [projector]
  have hs : atOnePoly (step X d) = step 1 d := by
    change (step X d).map (evalRingHom 1) = _
    apply Matrix.ext
    intro i j
    cases d <;> fin_cases i <;> fin_cases j <;> simp [step]
  rw [map_mul,hU,hs]
  cases d <;> decide

theorem atOnePoly_word (r : List Bool) :
    atOnePoly (projector * pencil r) = ((-1 : ℤ)^r.length) • atOnePoly projector := by
  induction r
  case nil => simp [show pencil [] = 1 from rfl]
  case cons d r ih =>
    rw [pencil_cons,← mul_assoc,map_mul,atOnePoly_eigen,neg_mul,← map_mul,ih,
      List.length_cons,pow_succ',mul_smul,neg_one_smul]

theorem link_one (r : List Bool) : eval 1 (link r) = (-1)^r.length := by
  unfold link bridge
  simp only [edge, Bool.false_eq_true, ite_false]
  change atOnePoly (projector * pencil r * projector) 0 0 = _
  rw [map_mul,atOnePoly_word,smul_mul_assoc,← map_mul,proj_square,Matrix.smul_apply,smul_eq_mul]
  change _ * eval 1 ((disc • projector) 0 0) = _
  simp [disc,projector]

def moment (r : List Bool) : ℤ := (-1)^r.length * eval 1 (derivative (link r))

theorem Square.moment_eq {r : List Bool} {n : ℕ} (h : Square (List.replicate n true ++ r)) :
    moment r = high (List.replicate n true ++ r) + (1 : ℤ) := by
  have hc := h.center
  have he := moment_sum (link r) (2 * high (List.replicate n true ++ r) + 2) (by omega)
  rw [h.reciprocal,link_one] at he
  push_cast at he
  have hu : ((-1 : ℤ)^r.length)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
  unfold moment
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  linear_combination (-1 : ℤ)^r.length * he + (2*(high (List.replicate n true ++ r) : ℤ)+2) * hu

theorem Square.moment_gap {r : List Bool} {n : ℕ} (h : Square (List.replicate n true ++ r)) :
    2*(n : ℤ) + r.length + r.count true + 3 = 3*moment r := by
  have hc := h.closed
  rw [h.moment_eq]
  simp [Closed,high] at hc ⊢
  omega

end
end Burau4.Compass
