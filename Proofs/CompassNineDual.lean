import Proofs.CompassNineSlots

/-! Nine rank-one tests separate arbitrary matrices, integrally.
The explicit right inverse is scaled by six, which is cancellable. -/
namespace Burau4.Compass.Nine
noncomputable section

abbrev J := Fin 3 × Fin 3
abbrev KM := Matrix (Fin 3) (Fin 3) K
abbrev idx : J ≃ I := finProdFinEquiv

def entry (v : V) : Fin 3 → K := ![v.1,v.2.1,v.2.2]
def mult (A : KM) (v : V) : V :=
  let f := A.mulVec (entry v)
  (f 0,f 1,f 2)

def test : Matrix J J K := Matrix.of fun i j =>
  entry (row (idx i)) j.1 * entry (rep (idx i)) j.2

def dual : Matrix J J K := Matrix.of fun i j =>
  2 * entry (rep (idx j)) i.1 * entry (row (idx j)) i.2 - if i.1 = i.2 then 1 else 0

def flat (A : KM) (i : J) := A i.1 i.2

theorem measure (i : J) (A : KM) :
    test.mulVec (flat A) i = inner (row (idx i)) (mult A (rep (idx i))) := by
  simp [test,flat,mult,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,inner,entry]
  ring

theorem test_dual : test * dual = (6 : K) • (1 : Matrix J J K) := by
  have he (i j : J) : (test * dual) i j =
      2 * (inner (row (idx i)) (rep (idx j)) * inner (row (idx j)) (rep (idx i))) -
      inner (row (idx i)) (rep (idx i)) := by
    simp [test,dual,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_three,entry,inner]
    ring
  apply Matrix.ext
  intro i j
  rw [he,overlap,norm_rep,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases hh : i = j <;> simp [hh]
  ring


theorem test_zero {v : J → K} (h : test.mulVec v = 0) : v = 0 := by
  have hh := congrArg (fun u => test.adjugate.mulVec u) h
  rw [Matrix.mulVec_zero,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
    Matrix.smul_mulVec,Matrix.one_mulVec] at hh
  have he := congrArg (fun u => dual.det • u) hh
  rw [smul_zero,← mul_smul,mul_comm,← Matrix.det_mul,test_dual,Matrix.det_smul,
    Matrix.det_one,mul_one] at he
  have ht : (6 : K)^Fintype.card J = ((6 : ℤ)^Fintype.card J : ℤ) := by norm_cast
  rw [ht,Int.cast_smul_eq_zsmul] at he
  exact (smul_eq_zero.mp he).resolve_left (by positivity)

theorem separate {A B : KM} (hh : ∀ i, inner (row i) (mult A (rep i)) =
    inner (row i) (mult B (rep i))) : A = B := by
  have he : test.mulVec (flat A - flat B) = 0 := by
    rw [Matrix.mulVec_sub,sub_eq_zero]
    funext j
    rw [measure,measure,hh]
  have hv := sub_eq_zero.mp (test_zero he)
  exact Matrix.ext fun i j => congrFun hv (i,j)

end
end Burau4.Compass.Nine
