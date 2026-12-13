import Proofs.CompassSuffixHeight

/-! A P gap of length n forces two independent coordinates of
the suffix to vanish to order n. The global degree bound caps n. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def NearP (n : ℕ) (A : PM) :=
  X^(n+1) ∣ X*A 0 0 + A 1 0 ∧ X^n ∣ A 1 0 + A 2 0

theorem near_start (r : List Bool) : NearP 0 (rightSide r) := by
  simp only [NearP,pow_zero,one_dvd,and_true,zero_add,pow_one]
  refine dvd_add (dvd_mul_right _ _) ?_
  cases r with
  | nil => simp [rightSide,pencil,vec]
  | cons d r =>
    rw [rightSide,pencil_cons,mul_assoc]
    cases d <;> simp [step,Matrix.vecMul,dotProduct,Fin.sum_univ_three]

theorem NearP.advance {n : ℕ} {A : PM} (h : NearP n A) :
    NearP (n+1) (step (X : ℤ[X]) true * A : PM) := by
  have he : X * (step (X : ℤ[X]) true * A : PM) 0 0 + (step (X : ℤ[X]) true * A : PM) 1 0 =
      -X * ((X*A 0 0 + A 1 0) + X*(A 1 0 + A 2 0)) := by
    simp [Compass.step,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
    ring
  have hh : (step (X : ℤ[X]) true * A : PM) 1 0 + (step (X : ℤ[X]) true * A : PM) 2 0 = X*A 0 0 + A 1 0 := by
    simp [Compass.step,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  rw [NearP,he,hh,pow_succ' _ (n+1)]
  refine ⟨mul_dvd_mul (by simp) (dvd_add h.1 ?_),h.1⟩
  rw [pow_succ']
  exact mul_dvd_mul_left _ h.2

theorem near_run (r : List Bool) (n : ℕ) :
    NearP n (rightSide (List.replicate n true ++ r)) := by
  induction n with
  | zero => exact near_start r
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,rightSide,pencil_cons,mul_assoc]
    exact ih.advance

theorem NearP.zero {A : PM} {n a : ℕ} (h : NearP n A) (ha : Below a A) (hn : a < n) :
    size true A = 0 := by
  have hf : (X * A 0 0 + A 1 0).natDegree ≤ a+1 :=
    natDegree_add_le_of_degree_le (natDegree_mul_le.trans
      (by rw [natDegree_X]; have := ha.1; omega)) (ha.2.1.trans (Nat.le_succ _))
  have hg := natDegree_add_le_of_degree_le ha.2.1 (lower_X ha.2.2)
  have he {p : ℤ[X]} {i : ℕ} (hp : X^i ∣ p) (hi : p.natDegree < i) : p = 0 := by
    by_contra ht
    have := natDegree_le_of_dvd hp ht
    rw [natDegree_X_pow] at this
    omega
  have hb : A 1 0 = -(X*A 0 0) := by linear_combination he h.1 (by omega)
  have hc : A 2 0 = X*A 0 0 := by linear_combination he h.2 (by omega) - hb
  simp [size,off,axis,disc,projector,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,hb,hc]
  ring

theorem MinimalLine.p_bound {l r : List Bool} {n a : ℕ}
    (h : MinimalLine (run l true n r)) (hp : link (run l true n r) = phase (run l true n r) a * disc) :
    n ≤ a+2 := by
  by_contra! hn
  have hh := h.returns.height hp
  have hz := (near_run r n).zero (Below.suffix (l := l) hh) hn
  rw [rightSide,pencil_append,mul_assoc,← rightSide] at hz
  have he := (ratio_run true (rightSide r) n).1
  change size true _ = X^(2*n) * size true _ at he
  rw [he] at hz
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (h.plane (by omega)) hz

end
end Burau4.Compass.OpenSlot
