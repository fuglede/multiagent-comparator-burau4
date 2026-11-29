import Proofs.ExteriorOddNegativePoint

/-! The coordinate change is constant through a product. At the negative
point the common matrix is nonnegative and the two variable signs
are determined by run parity. -/

namespace Burau4.ExteriorOddEndpoint

open scoped Matrix

noncomputable section

private abbrev QMatrix := Matrix (Fin 3) (Fin 3) ℚ
private abbrev radius : ℚ := 1 / 10

/-- Conjugating a list of transfers conjugates each factor by the same
involutory matrix. The factors are in written matrix order. -/
theorem pointTransfers_common_matrix {z : ℚ} (hz : 1+z ≠ 0)
    (factors : List (ℚ × ℕ)) :
    let a := 1/(1+z+z^2)
    let b := (1+z^2)/(1+z+z^2)
    let gauge : QMatrix := !![1,0,0; 0,1,0; b,0,-1]
    let common : QMatrix := !![a,1,1; b,0,-z; b*a,b-1,b]
    gauge*((factors.map fun p => pointTransfer z p.1 p.2).prod)*gauge =
      (factors.map fun p => common*Matrix.diagonal ![1,p.1,z^(3*p.2+2)]).prod := by
  intro a b gauge common
  have hg : gauge*gauge = 1 := (pointTransfer_common_matrix hz 0 0).1
  induction factors with
  | nil => simpa only [List.map_nil,List.prod_nil,mul_one] using hg
  | cons head rest ih =>
    obtain ⟨r,k⟩ := head
    let transfer := pointTransfer z r k
    let restProduct := (rest.map fun p => pointTransfer z p.1 p.2).prod
    simp only [List.map_cons,List.prod_cons]
    calc
      gauge*(transfer*restProduct)*gauge =
          gauge*transfer*(1 : QMatrix)*restProduct*gauge := by simp only [mul_one,mul_assoc]
      _ = (gauge*transfer*gauge)*(gauge*restProduct*gauge) := by
        rw [← hg]
        simp only [mul_assoc]
      _ = _ := by rw [(pointTransfer_common_matrix hz r k).2,ih]

private def factorsWithPredecessors (z : ℚ) (start : ℕ) (intervals : List (ℕ × ℕ)) :
    List (ℚ × ℕ) :=
  intervals.zipWith (fun p previous => (pointCoupling z previous p.1 p.2,p.2))
    ((intervals.map Prod.fst).drop 1 ++ [start])

private theorem factorsWithPredecessors_certificate (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    (start : ℕ) (intervals : List (ℕ × ℕ)) :
    PointCertificate z start ((intervals.head?.map Prod.fst).getD start)
      ((intervals.map fun p => run p.1 p.2).prod) (intervals.map intervalOrder).sum
      (((factorsWithPredecessors z start intervals).map fun p => pointTransfer z p.1 p.2).prod) := by
  induction intervals with
  | nil => simp [factorsWithPredecessors,PointCertificate]
  | cons head rest ih =>
    obtain ⟨b,k⟩ := head
    cases rest with
    | nil =>
      simpa [factorsWithPredecessors,intervalOrder] using PointCertificate.interval z hz start b k
    | cons previous rest =>
      obtain ⟨c,j⟩ := previous
      have hc := (PointCertificate.interval z hz c b k).mul ih
      simpa only [factorsWithPredecessors,List.map_cons,List.prod_cons,List.sum_cons,intervalOrder,
        List.drop_succ_cons,List.drop_zero,List.cons_append,List.zipWith_cons_cons,List.head?_cons,
        Option.map_some,Option.getD_some] using hc

/-- If a closed Laurent interval product is the identity, the
common-matrix product is the prescribed Laurent scalar. -/
theorem common_matrix_of_raw_eq_one (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    (start : ℕ) (intervals : List (ℕ × ℕ))
    (hclose : (intervals.head?.map Prod.fst).getD start = start)
    (hraw : (intervals.map fun p => run p.1 p.2).prod = 1) :
    let a := 1/(1+(z : ℚ)+(z : ℚ)^2)
    let b := (1+(z : ℚ)^2)/(1+(z : ℚ)+(z : ℚ)^2)
    let common : QMatrix := !![a,1,1; b,0,-(z : ℚ); b*a,b-1,b]
    let factors := intervals.zipWith (fun p previous => (pointCoupling z previous p.1 p.2,p.2))
      ((intervals.map Prod.fst).drop 1 ++ [start])
    (factors.map fun p => common*Matrix.diagonal ![1,p.1,(z : ℚ)^(3*p.2+2)]).prod =
      (-(z : ℚ))^(intervals.map intervalOrder).sum • (1 : QMatrix) := by
  intro a b common factors
  let gauge : QMatrix := !![1,0,0; 0,1,0; b,0,-1]
  have h1z : 1+(z : ℚ) ≠ 0 := by
    intro h
    have hbad : (z : ℚ) = -1 := by linarith
    rw [hbad] at hz
    norm_num at hz
  have hg : gauge*gauge = 1 := (pointTransfer_common_matrix h1z 0 0).1
  let p := (factors.map fun t => pointTransfer z t.1 t.2).prod
  have hp := factorsWithPredecessors_certificate z hz start intervals
  rw [hclose] at hp
  have hscalar : p = (-(z : ℚ))^(intervals.map intervalOrder).sum • (1 : QMatrix) :=
    hp.eq_smul_of_eq_one hz hraw
  have hsim := pointTransfers_common_matrix h1z factors
  change gauge*p*gauge = _ at hsim
  rw [← hsim,hscalar,Matrix.mul_smul,Matrix.smul_mul,mul_one,hg]

/-- At the negative rational specialization the two nonconstant
diagonal entries have opposite signs. The displayed common matrix
has nonnegative entries. -/
theorem negativePoint_common_diagonal (previous b k : ℕ) :
    let gauge : QMatrix := !![1,0,0; 0,1,0; 101/91,0,-1]
    let common : QMatrix := !![100/91,1,1; 101/91,0,1/10; 10100/8281,10/91,101/91]
    gauge*pointTransfer (-radius) (pointCoupling (-radius) previous b k) k*gauge =
      common*Matrix.diagonal
        ![1,-((-1 : ℚ)^k)*radius^(incomingCost previous b k),(-1 : ℚ)^k*radius^(3*k+2)] := by
  have hpar : (-1 : ℚ)^(3*k+2) = (-1 : ℚ)^k := by
    rw [show 3*k+2 = 2*(k+1)+k by omega,pow_add,pow_mul]
    norm_num
  have hpower : (-radius)^(3*k+2) = (-1 : ℚ)^k*radius^(3*k+2) := by
    rw [show -radius = (-1 : ℚ)*radius by ring,mul_pow,hpar]
  have h := (pointTransfer_common_matrix (z := -radius) (by norm_num)
    (pointCoupling (-radius) previous b k) k).2
  change _*_ * _ = _ * Matrix.diagonal ![1,pointCoupling (-radius) previous b k,(-radius)^(3*k+2)]
    at h
  rw [hpower] at h
  simpa only [pointCoupling_neg, neg_neg,
    show (1 : ℚ)/(1+-radius+(-radius)^2)=100/91 by norm_num,
    show (1+(-radius)^2)/(1+-radius+(-radius)^2)=101/91 by norm_num,
    show (101/91 : ℚ)*(100/91)=10100/8281 by norm_num,
    show (101/91 : ℚ)-1=10/91 by norm_num] using h

end

end Burau4.ExteriorOddEndpoint
