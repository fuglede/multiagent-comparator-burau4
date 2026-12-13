import Proofs.TurnDegrees

/-! Divisibility by powers of a nonmonomial consumes Laurent width. -/
namespace Burau4.TurnDegrees
open LaurentPolynomial

theorem finite_ends {x : R} (h : x ≠ 0) : ∃ i j, Ends x i j ∧ 0 ≤ i+j := by
  let d : ℤ → WithBot ℤ := fun i => i
  have hn : invert x ≠ 0 := fun e => h (invert.injective (e.trans invert.map_zero.symm))
  obtain ⟨i,hi,he⟩ := AddMonoidAlgebra.exists_supDegree_mem_support d h
  obtain ⟨j,_,hj⟩ := AddMonoidAlgebra.exists_supDegree_mem_support d hn
  refine ⟨i,j,⟨(ReflectionSupport.degree_eq _).trans he,(ReflectionSupport.degree_eq _).trans hj⟩,?_⟩
  have ha : -i ∈ (invert x).coeff.support := by
    rw [Finsupp.mem_support_iff,invert_apply,neg_neg]
    exact Finsupp.mem_support_iff.mp hi
  have hb : ((-i : ℤ) : WithBot ℤ) ≤ (j : WithBot ℤ) := (Finset.le_sup (f := d) ha).trans_eq hj
  have := WithBot.coe_le_coe.mp hb
  omega

variable {x f : R} {i j u v : ℤ}

private theorem Ends.pow (a : Ends f u v) (k : ℕ) :
    Ends (f^k) (k*u) (k*v) := by
  induction k with
  | zero => simpa using ends_one
  | succ k ih =>
    simpa [pow_succ,add_mul] using ih.mul a

theorem Ends.order_bound {k : ℕ} (e : Ends x i j) (a : Ends f u v) (h : f^k ∣ x) :
    (k : ℤ)*(u+v) ≤ i+j := by
  obtain ⟨y,rfl⟩ := h
  have hy : y ≠ 0 := by
    intro he
    have hh := e.hi
    simp [he] at hh
  obtain ⟨p,q,ey,hv⟩ := finite_ends hy
  have ep := (a.pow k).mul ey
  have hh := WithBot.coe_injective (e.hi.symm.trans ep.hi)
  have hl := WithBot.coe_injective (e.lo.symm.trans ep.lo)
  rw [mul_add]
  omega

theorem Ends.separated (a : Ends f u v) (ha : 0 < u+v) (h : ∀ k : ℕ, f^k ∣ x) : x = 0 := by
  by_contra hn
  obtain ⟨i,j,e,_⟩ := finite_ends hn
  have hh := e.order_bound a (h ((i+j).toNat + 1))
  have hk : (↑((i+j).toNat + 1) : ℤ) ≤ ↑((i+j).toNat + 1) * (u+v) :=
    le_mul_of_one_le_right (by positivity) ha
  omega

end Burau4.TurnDegrees
