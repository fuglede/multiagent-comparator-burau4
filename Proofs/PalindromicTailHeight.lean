import Proofs.NormalizedReflectionFrame
import Proofs.PalindromicPlane

/-! The plane obstruction applies to arbitrary odd tails outside one signed
height. -/
namespace Burau4.PalindromicTailHeight

open Matrix LaurentPolynomial NormalizedReflectionFrame

noncomputable section

/-- The signed exponent of the second folding generator. -/
def height : F →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i then 1 else 0)

private def evalMinus : R →+* ℤ := eval₂ (RingHom.id ℤ) (-1 : ℤˣ)

private abbrev IntegerMatrix := Matrix (Fin 3) (Fin 3) ℤ

private def axisPower (n : ℤ) : IntegerMatrix :=
  !![1-n^2, -2*n-n^2, -2*n-2*n^2;
      2*n-n^2, 1-n^2, 2*n-2*n^2;
      n^2-n, n^2+n, 1+2*n^2]

private theorem axisPower_zero : axisPower 0 = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [axisPower]

private theorem axisPower_add (m n : ℤ) :
    axisPower (m+n) = axisPower m * axisPower n := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [axisPower, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def integerPowers : Multiplicative ℤ →* IntegerMatrixˣ where
  toFun n := ⟨axisPower n.toAdd, axisPower (-n.toAdd),
    by rw [← axisPower_add, add_neg_cancel, axisPower_zero],
    by rw [← axisPower_add, neg_add_cancel, axisPower_zero]⟩
  map_one' := Units.ext axisPower_zero
  map_mul' _ _ := Units.ext (axisPower_add _ _)

private theorem folded_at_minus (w : F) :
    (folded w).val.map evalMinus = axisPower (height w).toAdd := by
  let specialized := Matrix.GeneralLinearGroup.map (n := Fin 3) evalMinus
  have eq : specialized.comp folded = integerPowers.comp height := by
    apply FreeGroup.ext_hom
    intro i
    apply Units.ext
    simp only [MonoidHom.comp_apply, folded, height, FreeGroup.lift_apply_of]
    cases i
    · change (Matrix.diagonal ![-T (-1),-t,1] : M).map evalMinus = axisPower 0
      rw [axisPower_zero]
      apply Matrix.ext
      intro j k
      fin_cases j <;> fin_cases k <;> simp [evalMinus, t, eval₂_T]
    · let s : R := t + T (-1)
      let p : R := s - 1
      let q : R := 1 - t
      let S : M := !![0,1,0;1,0,0;0,0,1]
      let E : M := !![1,0,0;0,p,s*(1-T (-1));0,q,-p]
      change (S * E).map evalMinus = axisPower 1
      rw [Matrix.map_mul]
      apply Matrix.ext
      intro j k
      fin_cases j <;> fin_cases k <;>
        norm_num [S, E, p, q, s, evalMinus, t, eval₂_T, axisPower, Matrix.mul_apply,
          Fin.sum_univ_three]
  exact congrArg Units.val (DFunLike.congr_fun eq w)

/-- The two plane coordinates of an odd first column at the negative unit. -/
private theorem odd_plane_at_minus (w : F) :
    let n := (height w).toAdd
    evalMinus ((odd w).val 1 0) = 1-n^2 ∧
      evalMinus ((odd w).val 2 0) = n^2+n := by
  have hswap : swap.val.map evalMinus = (!![0,1,0;1,0,0;0,0,1] : IntegerMatrix) := by
    change (!![0,1,0;1,0,0;0,0,1] : M).map evalMinus = _
    apply Matrix.ext
    intro j k
    fin_cases j <;> fin_cases k <;> simp
  have hmatrix : (odd w).val.map evalMinus =
      axisPower (height w).toAdd * (!![0,1,0;1,0,0;0,0,1] : IntegerMatrix) := by
    rw [odd, Units.val_mul, Matrix.map_mul, folded_at_minus, hswap]
  have h1 := congrArg (fun X : IntegerMatrix => X 1 0) hmatrix
  have h2 := congrArg (fun X : IntegerMatrix => X 2 0) hmatrix
  constructor
  · simpa [axisPower, Matrix.mul_apply, Fin.sum_univ_three] using h1
  · simpa [axisPower, Matrix.mul_apply, Fin.sum_univ_three] using h2

/-- Outside signed height minus one an odd tail has a nonisotropic projection
of its first column to the last two coordinates. -/
theorem odd_tail_plane_norm_ne_zero (w : F) (h : (height w).toAdd ≠ -1) :
    (odd w).val 1 0 * invert ((odd w).val 1 0) +
      LaurentNorm.s * (odd w).val 2 0 * invert ((odd w).val 2 0) ≠ 0 := by
  let y := (odd w).val 1 0
  let z := (odd w).val 2 0
  intro hn
  have hz : LaurentNorm.norm 0 y z = 0 := by
    simpa [LaurentNorm.norm, LaurentNorm.scalar, y, z, mul_assoc, mul_comm, mul_left_comm]
      using hn
  obtain ⟨_, hy, hz⟩ := LaurentNorm.anisotropic hz
  obtain ⟨h1, h2⟩ := odd_plane_at_minus w
  rw [show (odd w).val 1 0 = 0 from hy, map_zero] at h1
  rw [show (odd w).val 2 0 = 0 from hz, map_zero] at h2
  exact h (by linarith)

set_option maxHeartbeats 400000 in
/-- A determinant-one plane factor is trivial when its involutive odd tail
has signed height other than minus one and the product is involutive. -/
theorem identity_of_odd_tail (w : F) (h : (height w).toAdd ≠ -1)
    {a b c d : R} (hdet : a * d - b * c = 1)
    (hiso : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R).transpose.map invert *
      !![1, 0; 0, LaurentNorm.s] * !![a, b; c, d] = !![1, 0; 0, LaurentNorm.s])
    (hV : (odd w).val ^ 2 = 1)
    (hG : (!![1, 0, 0; 0, a, b; 0, c, d] * (odd w).val) ^ 2 = 1) :
    (!![1, 0, 0; 0, a, b; 0, c, d] : M) = 1 := by
  have hs : invert LaurentNorm.s = LaurentNorm.s := by simp [LaurentNorm.s, add_comm]
  exact PalindromicPlane.identity_of_involutive_tail (R := R) invert.toRingHom
    involutive_invert (s := LaurentNorm.s) (a := a) (b := b) (c := c) (d := d)
    hs (odd w).val hdet hiso hV hG (odd_tail_plane_norm_ne_zero w h)

end

end Burau4.PalindromicTailHeight
