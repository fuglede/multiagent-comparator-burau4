import Proofs.QuaternionSkew
import Proofs.QuaternionSeparation

/-! No collapsing iterated commutators with a conjugator from the
quaternion cover. Cyclicity of trace and positivity suffice, even
when the two initial coefficients commute. -/
namespace Burau4.QuaternionCover
open Matrix MatrixAnisotropyBridge NormalizedReflectionFrame
open scoped commutatorElement
noncomputable section

private theorem fixed : reflect root = root := by
  apply QuadraticAlgebra.ext <;> simp [reflect,root]

private theorem reduce_reflect (z : Ram) : reduce (reflect z) = conjugation (reduce z) :=
  bar_eval z.re

theorem Term.skew {x : F} {n : ℕ} {A : Mat} (h : Term x n A) (hn : 0 < n) :
    Skew A := by
  have hh := h.inv hn
  obtain ⟨X,hx,rfl⟩ := h
  have he : Term x⁻¹ n (adj conjugation (X.map reduce)) := by
    refine ⟨adj reflect X,?_,?_⟩
    · rw [← gauge_adjoint,hx,adj_add,adj_one]
      congr 1
      apply Matrix.ext
      intro i j
      change reflect (root^n * X j i) = root^n * reflect (X j i)
      rw [map_mul,map_pow,fixed]
    · apply Matrix.ext
      intro i j
      exact reduce_reflect _
  exact he.unique hh

private theorem square_trace {X Y U V : Large} (hX : V*X = 1) (hV : X*V = 1)
    (hu : X*Y = U*Y*X) (hc : X*U = U*X) :
    trace ((U-1)*(U-1)*Y) = 0 := by
  let D := U-1
  have e : X*D = D*X := by simp [D,mul_sub,sub_mul,hc]
  have ee : X * (D*Y) = D*U*Y*X := by
    rw [← mul_assoc,e,mul_assoc D,hu]
    simp only [mul_assoc]
  change trace (D * (U-1) * Y) = 0
  rw [mul_sub,mul_one,sub_mul,trace_sub,sub_eq_zero]
  calc
    _ = trace (D*U*Y*(X*V)) := by rw [hV,mul_one]
    _ = _ := by rw [← mul_assoc,← ee,trace_mul_comm,← mul_assoc,hX,one_mul]

private theorem trace_reduced {X Y : Large} (h : trace (X*X*Y) = 0)
    (hy : Y.map reduce = 1) : trace (X.map reduce * X.map reduce) = 0 := by
  have he : trace ((X*X*Y).map reduce) = 0 := by
    simpa only [trace,diag_apply,map_apply,map_sum,map_zero] using congrArg reduce h
  simpa only [Matrix.map_mul,hy,mul_one] using he

theorem Term.trace_ne {x : F} {n : ℕ} {A : Mat} (h : Term x n A) (hn : 0 < n)
    (ha : A ≠ 0) (Y : Large) (hy : Y.map reduce = 1) :
    trace ((gauge x-1)*(gauge x-1)*Y) ≠ 0 := by
  intro e
  have hs : adj conjugation A = -A := h.skew hn
  obtain ⟨X,hx,rfl⟩ := h
  rw [hx,add_sub_cancel_left,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,trace_smul,trace_smul] at e
  have hh : trace (X*X*Y) = 0 := regular_pow n (regular_pow n e)
  apply ha
  apply positive
  rw [hs,neg_mul,trace_neg,trace_reduced hh hy,neg_zero]

private theorem gauge_base (y : cover) : (gauge y).map reduce = 1 := by
  obtain ⟨Y,hy,_⟩ := first_term y
  rw [hy,pow_one]
  apply Matrix.ext
  intro i j
  change reduce ((1 : Large) i j + root * Y i j) = _
  simp [Matrix.one_apply]

theorem engel {x : F} (y : cover)
    (h : rho (foldFree ⁅x,⁅x,(y : F)⁆⁆) = 1) : rho (foldFree ⁅x,(y : F)⁆) = 1 := by
  have hm : ⁅x,(y : F)⁆ ∈ cover := by
    change project _ = 1
    rw [map_commutatorElement,show project (y : F) = 1 from y.property]
    simp [commutatorElement_def]
  by_contra hn
  obtain ⟨n,A,hp,ht,ha⟩ := leading_term ⟨_,hm⟩ hn
  apply ht.trace_ne hp ha _ (gauge_base y)
  apply square_trace (X := gauge x) (V := gauge x⁻¹)
  · rw [← map_mul,inv_mul_cancel,map_one]
  · rw [← map_mul,mul_inv_cancel,map_one]
  · change gauge x * gauge (y : F) = gauge ⁅x,(y : F)⁆ * gauge (y : F) * gauge x
    simp only [← map_mul,commutatorElement_def]
    congr 1
    group
  · have hh := gauge_eq_one h
    let u := ⁅x,(y : F)⁆
    change gauge ⁅x,u⁆ = 1 at hh
    change gauge x * gauge u = gauge u * gauge x
    rw [← map_mul,← map_mul,show x*u = ⁅x,u⁆*(u*x) by rw [commutatorElement_def]; group,
      map_mul,hh,one_mul]

end
end Burau4.QuaternionCover
