import Proofs.ExteriorOddEndpointPolynomial
import Proofs.ExteriorOddLaurentFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Laurent identities that realize the endpoint polynomial factors. -/

namespace Burau4.ExteriorOddEndpoint

open CubePingPong ExteriorOddLaurentFrame LaurentLeadingProducts Polynomial
open LaurentPolynomial (T)

noncomputable section

private abbrev Pol := Polynomial ℤ

noncomputable def reverse : M →+* M :=
  (LaurentPolynomial.invert.toAlgHom.toRingHom : R →+* R).mapMatrix

private theorem reverse_smul (a : R) (p : M) :
    reverse (a • p) = LaurentPolynomial.invert a • reverse p := by
  ext i j
  simp [reverse, smul_eq_mul]

@[simp] private theorem reverse_t : LaurentPolynomial.invert t = (T (-1) : R) := by
  simp [t]

private theorem T_ne_zero (i : ℤ) : (T i : R) ≠ 0 :=
  (LaurentPolynomial.isUnit_T i).ne_zero

private theorem t_ne_zero : t ≠ 0 := T_ne_zero 1

/-- The polynomial reversal of the unweighted sparse model. -/
def unweighted (k : ℕ) : P :=
  !![0, -(xi k).1, -(xi k).2;
     0, (eta k).1, (eta k).2;
     -(X*runPower k*(1+X)), 0, 0]

private def pairAtInfinity : P :=
  !![X^3,0,0;
     0,X-X^2+X^3,X-X^2;
     0,1-X+X^2-X^3,1-X+X^2]

private theorem unweighted_succ (k : ℕ) :
    unweighted (k+1) = unweighted k * pairAtInfinity := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [unweighted, pairAtInfinity, xi, eta, row, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    try rw [runPower, show 3*(k+1)=3*k+3 by omega, pow_add, ← runPower]
    ring

private theorem unweighted_pow (k : ℕ) :
    unweighted k = unweighted 0 * pairAtInfinity^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [unweighted_succ, ih, pow_succ, mul_assoc]

private theorem unweighted_base :
    embed (unweighted 0) = t^5 • reverse initial := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [unweighted, xi, eta, row, runPower, embed, reverse, initial, smul_eq_mul,
      -Polynomial.toLaurent_X_pow] <;> ring_nf
  all_goals
    simp only [t, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    norm_num

private theorem reversed_pair :
    embed pairAtInfinity = t^3 • reverse repeatPair := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pairAtInfinity, embed, reverse, repeatPair, smul_eq_mul,
      -Polynomial.toLaurent_X_pow] <;> ring_nf
  all_goals
    simp only [t, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    norm_num
  all_goals ring

theorem unweighted_interpreted (k : ℕ) :
    embed (unweighted k) = t^(5+3*k) • (reverse initial * (reverse repeatPair)^k) := by
  rw [unweighted_pow, map_mul, map_pow, unweighted_base, reversed_pair, smul_pow,
    smul_mul_smul_comm, ← pow_mul, ← pow_add]

def magnitudeSign (b : ℕ) : ℤ := (-1)^(b+1)

theorem sign_succ (b : ℕ) : magnitudeSign (b+1) = -magnitudeSign b := by
  simp [magnitudeSign, pow_succ, mul_neg, add_assoc]

theorem sign_square (b : ℕ) : magnitudeSign b * magnitudeSign b = 1 := by
  induction b with
  | zero => decide
  | succ b ih => rw [sign_succ, neg_mul_neg, ih]

private noncomputable def weight (b : ℕ) : M :=
  Matrix.diagonal ![(magnitudeSign b : R) * T ((b : ℤ)-1), 1,
    (magnitudeSign b : R) * T (1-(b : ℤ))]

private theorem weight_zero : weight 0 = reverse firstDiagonalInverse := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [weight, magnitudeSign, reverse, firstDiagonalInverse, t]

private theorem weight_succ (b : ℕ) : weight (b+1) = reverse firstDiagonal * weight b := by
  have hdiag : reverse firstDiagonal = Matrix.diagonal ![-t,1,-(T (-1) : R)] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [reverse, firstDiagonal, t]
  simp only [hdiag, weight, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · change (magnitudeSign (b+1) : R) * T (((b+1 : ℕ) : ℤ)-1) =
      -t * ((magnitudeSign b : R) * T ((b : ℤ)-1))
    simp only [sign_succ, Int.cast_neg, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have h : (T ((b : ℤ)-1) : R)*t = T (b : ℤ) := by
      rw [t, ← LaurentPolynomial.T_add, sub_add_cancel]
    rw [← h]
    ring
  · change (1 : R) = 1*1
    simp
  · change (magnitudeSign (b+1) : R) * T (1-((b+1 : ℕ) : ℤ)) =
      -(T (-1) : R) * ((magnitudeSign b : R) * T (1-(b : ℤ)))
    simp only [sign_succ, Int.cast_neg, Nat.cast_add, Nat.cast_one]
    have hb : 1 - ((b : ℤ)+1) = -(b : ℤ) := by omega
    rw [hb]
    have h : (T (1-(b : ℤ)) : R)*T (-1) = T (-(b : ℤ)) := by
      rw [← LaurentPolynomial.T_add, show 1-(b : ℤ)+(-1) = -(b : ℤ) by omega]
    rw [← h]
    ring

def run (b k : ℕ) : M :=
  signedBlockMatrix (b+1,false) * negativeTurn^(2*k+1)

private theorem scaledInterval_succ (n k : ℕ) :
    scaledInterval (n+1) k = firstMatrix * scaledInterval n k := by
  simp [scaledInterval, signedBlockMatrix, pow_succ', mul_assoc]

private theorem reversed_interval (b k : ℕ) :
    reverse (scaledInterval (b+1) k) * reverse frame =
      reverse frame * (weight b * (reverse initial * (reverse repeatPair)^k)) := by
  induction b with
  | zero =>
    have h := congrArg reverse (unit_weight_intertwines k)
    simpa only [map_mul, map_pow, weight_zero] using h
  | succ b ih =>
    have hH : reverse firstMatrix * reverse frame = reverse frame * reverse firstDiagonal := by
      simpa only [map_mul] using congrArg reverse first_intertwines
    rw [scaledInterval_succ, map_mul, mul_assoc, ih, ← mul_assoc, hH,
      mul_assoc, ← mul_assoc (reverse firstDiagonal), ← weight_succ]

private theorem reversed_multiplier (k : ℕ) :
    t^(5+3*k) * LaurentPolynomial.invert (-((1+t)*t^(k+3))) =
      - (t^(2*k+1)*(1+t)) := by
  rw [map_neg, map_mul, map_add, map_one, map_pow, reverse_t, mul_neg, neg_inj]
  rw [mul_comm (1+T (-1) : R), ← mul_assoc]
  simp only [t, LaurentPolynomial.T_pow, mul_one, ← LaurentPolynomial.T_add]
  have h₁ : ((5+3*k : ℕ) : ℤ) + (k+3 : ℕ)*(-1 : ℤ) = (2*k+1 : ℕ) + 1 := by
    push_cast
    omega
  rw [h₁, LaurentPolynomial.T_add]
  simp only [mul_add, mul_one, ← LaurentPolynomial.T_add]
  have h₂ : ((2*k+1 : ℕ) : ℤ)+1+(-1) = (2*k+1 : ℕ) := by omega
  rw [h₂]
  ring

/-- The raw Laurent interval after reversal, before the common chart. -/
theorem interval_interpreted (b k : ℕ) :
    ((X^(2*k+1)*Polynomial.C (-magnitudeSign b)*(1+X)).toLaurent) •
        (reverse (run b k) * reverse frame) =
      reverse frame * ((magnitudeSign b : R) • (weight b * embed (unweighted k))) := by
  calc
    _ = ((magnitudeSign b : R)*t^(5+3*k)) •
          (reverse (scaledInterval (b+1) k) * reverse frame) := by
      rw [scaledInterval_eq, reverse_smul, Matrix.smul_mul, smul_smul, mul_assoc (magnitudeSign b : R),
        reversed_multiplier]
      simp only [run]
      congr 1
      simp [t, -Polynomial.toLaurent_X_pow]
      ring
    _ = ((magnitudeSign b : R)*t^(5+3*k)) •
          (reverse frame * (weight b * (reverse initial * (reverse repeatPair)^k))) :=
      congrArg (fun A : M => ((magnitudeSign b : R)*t^(5+3*k)) • A)
        (reversed_interval b k)
    _ = _ := by simp only [unweighted_interpreted, Matrix.mul_smul, smul_smul]

/-- The common chart for magnitudes `b+1` and `b+2`. -/
noncomputable def chart (b : ℕ) : M :=
  !![T (b : ℤ),0,0; 0,t,-1; 0,0,1]

noncomputable def endpointFrame (b : ℕ) : M := reverse frame * chart b

private theorem reverseFrame_det : (reverse frame).det ≠ 0 := by
  have hdet : LaurentPolynomial.invert frame.det = (reverse frame).det :=
    LaurentPolynomial.invert.map_det frame
  rw [← hdet]
  exact (map_ne_zero_iff _ LaurentPolynomial.invert.injective).mpr frame_det_ne_zero

theorem endpointFrame_det (b : ℕ) : (endpointFrame b).det ≠ 0 := by
  rw [endpointFrame, Matrix.det_mul]
  apply mul_ne_zero reverseFrame_det
  simpa [chart, Matrix.det_fin_three] using
    mul_ne_zero (T_ne_zero (b : ℤ)) t_ne_zero

section Chart

@[local simp] private theorem toLaurent_X_t : (X : Pol).toLaurent = t :=
  Polynomial.toLaurent_X

private def sparse (a s : ℤ) (k : ℕ) : M :=
  !![0, -(T a * (xi k).1.toLaurent), -(T a * (xi k).2.toLaurent);
     0, (s : R)*(eta k).1.toLaurent, (s : R)*(eta k).2.toLaurent;
     -(T (-a)*t*(runPower k).toLaurent*(1+t)), 0, 0]

private theorem weighted_sparse (b k : ℕ) :
    (magnitudeSign b : R) • (weight b * embed (unweighted k)) =
      sparse ((b : ℤ)-1) (magnitudeSign b) k := by
  have hs : (magnitudeSign b : R) * (magnitudeSign b : R) = 1 := by
    rw [← Int.cast_mul, sign_square, Int.cast_one]
  have he : -((b : ℤ)-1) = 1-(b : ℤ) := by omega
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [weight, embed, unweighted, sparse, Matrix.diagonal_mul, smul_eq_mul, he,
      mul_neg, ← mul_assoc, hs, -Polynomial.toLaurent_X, -Polynomial.toLaurent_X_pow,
      -LaurentPolynomial.T_pow, -LaurentPolynomial.mul_T_assoc]

private theorem xi_reversed (k : ℕ) :
    (xi k).2.toLaurent = t^3*(runPower k).toLaurent*(1+t)+(xi k).1.toLaurent := by
  have h := congrArg (Polynomial.toLaurent : Pol →+* R) (xi_sub k)
  apply sub_eq_iff_eq_add.mp
  simpa [-Polynomial.toLaurent_X, -Polynomial.toLaurent_X_pow, -LaurentPolynomial.T_pow,
    -LaurentPolynomial.mul_T_assoc] using h

private theorem eta_reversed (k : ℕ) :
    (eta k).2.toLaurent = -(t^2*(runPower k).toLaurent*(1+t))+(eta k).1.toLaurent := by
  have h := congrArg (Polynomial.toLaurent : Pol →+* R) (eta_sub k)
  apply sub_eq_iff_eq_add.mp
  simpa [-Polynomial.toLaurent_X, -Polynomial.toLaurent_X_pow, -LaurentPolynomial.T_pow,
    -LaurentPolynomial.mul_T_assoc] using h

private theorem low_chart (b k : ℕ) (s : ℤ) :
    sparse ((b : ℤ)-1) s k * chart b = chart b * embed (low s k) := by
  have hleft : (T ((b : ℤ)-1) : R)*t = T (b : ℤ) := by
    rw [t, ← LaurentPolynomial.T_add, sub_add_cancel]
  have hright : (T (1-(b : ℤ)) : R)*T (b : ℤ) = t := by
    rw [← LaurentPolynomial.T_add, show 1-(b : ℤ)+(b : ℤ)=1 by omega]
    rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [sparse, chart, low, embed, Matrix.mul_apply, Fin.sum_univ_three,
      xi_reversed, eta_reversed, neg_sub, -Polynomial.toLaurent_X, -Polynomial.toLaurent_X_pow,
      -LaurentPolynomial.T_pow, -LaurentPolynomial.mul_T_assoc]
  all_goals try (ring_nf; done)
  case «0».«1» => linear_combination (xi k).1.toLaurent * hleft
  case «0».«2» => linear_combination -(t^2*(runPower k).toLaurent*(1+t)) * hleft
  case «2».«0» => linear_combination (t*(runPower k).toLaurent*(1+t)) * hright

private theorem high_chart (b k : ℕ) (s : ℤ) :
    sparse (b : ℤ) (-s) k * chart b = chart b * embed (high s k) := by
  have hright : (T (-(b : ℤ)) : R)*T (b : ℤ) = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [sparse, chart, high, embed, Matrix.mul_apply, Fin.sum_univ_three,
      xi_reversed, eta_reversed, -Polynomial.toLaurent_X, -Polynomial.toLaurent_X_pow,
      -LaurentPolynomial.T_pow, -LaurentPolynomial.mul_T_assoc]
  all_goals try (ring_nf; done)
  linear_combination (t*(runPower k).toLaurent*(1+t)) * hright

def correction (b : ℕ) : Pol := Polynomial.C (-magnitudeSign b)*(1+X)

theorem low_interpreted (b k : ℕ) :
    ((X^(2*k+1)*correction b).toLaurent) •
        (reverse (run b k) * endpointFrame b) =
      endpointFrame b * embed (low (magnitudeSign b) k) := by
  unfold endpointFrame correction
  calc
    _ = (((X^(2*k+1)*Polynomial.C (-magnitudeSign b)*(1+X)).toLaurent) •
          (reverse (run b k)*reverse frame)) * chart b := by
      rw [Matrix.smul_mul, mul_assoc (reverse (run b k))]
      simp only [mul_assoc]
    _ = _ := by rw [interval_interpreted, weighted_sparse, mul_assoc, low_chart, ←mul_assoc]

theorem high_interpreted (b k : ℕ) :
    ((X^(2*k+1)*correction (b+1)).toLaurent) •
        (reverse (run (b+1) k) * endpointFrame b) =
      endpointFrame b * embed (high (magnitudeSign b) k) := by
  unfold endpointFrame correction
  calc
    _ = (((X^(2*k+1)*Polynomial.C (-magnitudeSign (b+1))*(1+X)).toLaurent) •
          (reverse (run (b+1) k)*reverse frame)) * chart b := by
      rw [Matrix.smul_mul, mul_assoc (reverse (run (b+1) k))]
      simp only [mul_assoc]
    _ = _ := by
      rw [interval_interpreted, weighted_sparse, mul_assoc]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sign_succ]
      rw [high_chart, ← mul_assoc]

private def unscaledChart (b : ℕ) : M :=
  !![T ((b : ℤ)-1),0,0; 0,1,-1; 0,0,1]

/-- The boundary frame after a positive turn of magnitude `b+1`. -/
def boundaryFrame (b : ℕ) : M := reverse frame * unscaledChart b

theorem boundaryFrame_det (b : ℕ) : (boundaryFrame b).det ≠ 0 := by
  rw [boundaryFrame, Matrix.det_mul]
  apply mul_ne_zero reverseFrame_det
  simpa [unscaledChart, Matrix.det_fin_three] using T_ne_zero ((b : ℤ)-1)

theorem boundaryFrame_det_eq (b : ℕ) :
    (boundaryFrame b).det = -((T (-1))^3*(1+T (-1)))*T ((b : ℤ)-1) := by
  have hf : frame.det = -(t^3*(1+t)) := by simp [frame, Matrix.det_fin_three]; ring
  have hr : LaurentPolynomial.invert frame.det = (reverse frame).det :=
    LaurentPolynomial.invert.map_det frame
  rw [boundaryFrame, Matrix.det_mul, ← hr, hf]
  simp [unscaledChart, Matrix.det_fin_three, reverse_t]

/-- The boundary transfer with its incoming cost kept as a Laurent exponent. -/
def laurentVarying (s : ℤ) (k : ℕ) (d : ℤ) : M :=
  !![0,-(xi k).1.toLaurent,-(t^3*(runPower k).toLaurent*(1+t));
     -(T d*(1+t)),(s : R)*(eta k).1.toLaurent,-((s : R)*t^2*(runPower k).toLaurent*(1+t));
     -(T d*(1+t)),0,0]

private theorem varying_chart (previous b k : ℕ) (d s : ℤ)
    (hd : d = 1+(previous : ℤ)-(b : ℤ)+3*(k : ℤ)) :
    sparse ((b : ℤ)-1) s k * unscaledChart previous =
      unscaledChart b * laurentVarying s k d := by
  have hshift : (T (1-(b : ℤ)) : R) * t * (runPower k).toLaurent *
      T ((previous : ℤ)-1) = T d := by
    simp only [runPower, Polynomial.toLaurent_X_pow, t,
      ← LaurentPolynomial.T_add, mul_one]
    congr 1
    push_cast
    omega
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [sparse, unscaledChart, laurentVarying, Matrix.mul_apply, Fin.sum_univ_three,
      xi_reversed, eta_reversed, neg_sub, -Polynomial.toLaurent_X, -Polynomial.toLaurent_X_pow,
      -LaurentPolynomial.T_pow, -LaurentPolynomial.mul_T_assoc]
  all_goals try (ring_nf; done)
  linear_combination (1+t) * hshift

theorem laurent_varying_interpreted (previous b k : ℕ) (d : ℤ)
    (hd : d = 1+(previous : ℤ)-(b : ℤ)+3*(k : ℤ)) :
    ((X^(2*k+1)*correction b).toLaurent) • (reverse (run b k) * boundaryFrame previous) =
      boundaryFrame b * laurentVarying (magnitudeSign b) k d := by
  unfold boundaryFrame
  calc
    _ = (((X^(2*k+1)*correction b).toLaurent) •
          (reverse (run b k)*reverse frame)) * unscaledChart previous := by
      rw [Matrix.smul_mul, mul_assoc (reverse (run b k))]
    _ = _ := by
      unfold correction
      rw [← mul_assoc (X^(2*k+1)), interval_interpreted, weighted_sparse, mul_assoc,
        varying_chart previous b k d _ hd,
        ← mul_assoc]

theorem varying_interpreted (previous b k d : ℕ)
    (hd : (d : ℤ) = 1+(previous : ℤ)-(b : ℤ)+3*(k : ℤ)) :
    ((X^(2*k+1)*correction b).toLaurent) • (reverse (run b k) * boundaryFrame previous) =
      boundaryFrame b * embed (varying (magnitudeSign b) k d) := by
  rw [laurent_varying_interpreted previous b k d hd]
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [laurentVarying, varying, embed, t, LaurentPolynomial.T_pow]

end Chart

end

end Burau4.ExteriorOddEndpoint
