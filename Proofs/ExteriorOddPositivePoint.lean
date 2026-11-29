import Proofs.ExteriorOddEndpointVarying
import Mathlib.Tactic.Linarith

/-! An odd-run cone at the rational specialization (t=10). -/

namespace Burau4.ExteriorOddEndpoint

open CubePingPong Polynomial LaurentPolynomial
open scoped Matrix

noncomputable section

private abbrev x : ℚ := 1/10
private abbrev QMatrix := Matrix (Fin 3) (Fin 3) ℚ
private abbrev Vector := Fin 3 → ℚ

private theorem point_pos : 0 < x := by norm_num
private theorem point_le_one : x ≤ 1 := by norm_num

private def pointPower (n : ℕ) : ℚ := x^n

private def pointEval : R →+* ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 x point_pos.ne')

private def pointMatrix : M →+* QMatrix := pointEval.mapMatrix

private def atPoint : Polynomial ℤ →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) x

private theorem point_T (d : ℤ) : pointEval (T d) = x^d := by
  simp [pointEval, LaurentPolynomial.eval₂_T]

private theorem point_t : pointEval t = x := by
  change pointEval (T 1) = x
  rw [point_T, zpow_one]

private theorem point_pol (p : Polynomial ℤ) : pointEval p.toLaurent = atPoint p := by
  exact LaurentPolynomial.eval₂_toLaurent _ _ p

private theorem atPoint_X : atPoint X = x := Polynomial.eval₂_X _ _

private def normalized (p : Polynomial ℤ) : ℚ := atPoint p/(1+x)

private theorem interpolate (a b c : Polynomial ℤ) :
    normalized (b+(a-b)*c) = normalized b+(normalized a-normalized b)*atPoint c := by
  simp only [normalized, map_add, map_mul, map_sub, div_eq_mul_inv]
  ring

private def bounded (y : ℚ) : Prop := (9/10 : ℚ) ≤ y ∧ y ≤ 1

private theorem row_bounds (base : Polynomial ℤ × Polynomial ℤ)
    (h : bounded (normalized base.1) ∧ bounded (normalized base.2)) (k : ℕ) :
    bounded (normalized (row base k).1) ∧ bounded (normalized (row base k).2) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := ih
    simp only [row, interpolate, map_add, map_sub, map_pow, atPoint_X, bounded]
    norm_num
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private def xiAt (k : ℕ) : ℚ := normalized (xi k).1
private def etaAt (k : ℕ) : ℚ := normalized (eta k).1

private theorem xi_bounds (k : ℕ) : bounded (xiAt k) := by
  apply (row_bounds (1-X^4,1+X^3) _ k).1
  norm_num [bounded, normalized, atPoint]

private theorem eta_bounds (k : ℕ) : bounded (etaAt k) := by
  apply (row_bounds (1+X^3,1-X^2) _ k).1
  norm_num [bounded, normalized, atPoint]

private def vLoss (k : ℕ) : ℚ := x^2*x^(3*k)
private def vGain (k : ℕ) : ℚ := x^3*x^(3*k)

private theorem vLoss_bounds (k : ℕ) : 0 ≤ vLoss k ∧ vLoss k ≤ 1/100 := by
  unfold vLoss
  exact ⟨by positivity, by
    have h := mul_le_of_le_one_right (pow_nonneg point_pos.le 2)
      (pow_le_one₀ (n := 3*k) point_pos.le point_le_one)
    norm_num at h ⊢
    exact h⟩

private theorem vGain_bounds (k : ℕ) : 0 ≤ vGain k ∧ vGain k ≤ 1/1000 := by
  unfold vGain
  exact ⟨by positivity, by
    have h := mul_le_of_le_one_right (pow_nonneg point_pos.le 3)
      (pow_le_one₀ (n := 3*k) point_pos.le point_le_one)
    norm_num at h ⊢
    exact h⟩

private def transfer (r : ℚ) (k : ℕ) : QMatrix :=
  !![etaAt k,r,-vLoss k; xiAt k,0,vGain k; 0,r,0]

private def inCone (w : Vector) : Prop :=
  0 < w 0 ∧ 0 ≤ w 1 ∧ w 1 ≤ 2*w 0 ∧ -(w 0) ≤ w 2 ∧ w 2 ≤ w 0

private theorem transfer_mulVec (r : ℚ) (k : ℕ) (w : Vector) :
    transfer r k *ᵥ w =
      ![etaAt k*w 0+r*w 1-vLoss k*w 2, xiAt k*w 0+vGain k*w 2, r*w 1] := by
  ext i
  fin_cases i <;> simp [transfer, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg,
    neg_mul]

private theorem transfer_preserves (r : ℚ) (k : ℕ) (hr : -x ≤ r) (w : Vector)
    (hw : inCone w) :
    let y := transfer r k *ᵥ w
    inCone y ∧ pointPower (2*k+1)*w 0 < y 0 := by
  obtain ⟨hu,hy₀,hy₁,hv₀,hv₁⟩ := hw
  obtain ⟨hξ₀,hξ₁⟩ := xi_bounds k
  obtain ⟨hη₀,_⟩ := eta_bounds k
  obtain ⟨hc₀,hc₁⟩ := vLoss_bounds k
  obtain ⟨hd₀,hd₁⟩ := vGain_bounds k
  let out := etaAt k*w 0+r*w 1-vLoss k*w 2
  let outY := xiAt k*w 0+vGain k*w 2
  have hry : -(1/5 : ℚ)*w 0 ≤ r*w 1 := by
    have h := mul_le_mul_of_nonneg_right hr hy₀
    norm_num at h
    linarith
  have hη := mul_le_mul_of_nonneg_right hη₀ hu.le
  have hvLoss : vLoss k*w 2 ≤ (1/100 : ℚ)*w 0 :=
    (mul_le_mul_of_nonneg_left hv₁ hc₀).trans
      (mul_le_mul_of_nonneg_right hc₁ hu.le)
  have hvGainLower : -(1/1000 : ℚ)*w 0 ≤ vGain k*w 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hv₀ hd₀
    have h₂ := mul_le_mul_of_nonneg_right hd₁ hu.le
    linarith
  have hvGainUpper : vGain k*w 2 ≤ (1/1000 : ℚ)*w 0 :=
    (mul_le_mul_of_nonneg_left hv₁ hd₀).trans
      (mul_le_mul_of_nonneg_right hd₁ hu.le)
  have hout : (69/100 : ℚ)*w 0 ≤ out := by dsimp [out]; linarith
  have hYmin : (899/1000 : ℚ)*w 0 ≤ outY := by
    dsimp [outY]
    linarith [mul_le_mul_of_nonneg_right hξ₀ hu.le]
  have hYmax : outY ≤ (1001/1000 : ℚ)*w 0 := by
    dsimp [outY]
    linarith [mul_le_mul_of_nonneg_right hξ₁ hu.le]
  have hgain : pointPower (2*k+1) ≤ x := by
    unfold pointPower
    rw [pow_succ']
    exact mul_le_of_le_one_right point_pos.le (pow_le_one₀ point_pos.le point_le_one)
  rw [transfer_mulVec]
  change (0<out ∧ 0≤outY ∧ outY≤2*out ∧ -out≤r*w 1 ∧ r*w 1≤out) ∧
    pointPower (2*k+1)*w 0<out
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, ?_⟩, ?_⟩
  · dsimp [out]
    linarith
  · have h := mul_le_mul_of_nonneg_right hgain hu.le
    norm_num at h
    linarith

private def pointGauge (s : ℤ) : QMatrix := !![0,-(s : ℚ),0; 1,0,0; 0,0,1]

private def pointFrame (b : ℕ) : QMatrix :=
  pointMatrix (boundaryFrame b) * pointGauge (magnitudeSign b)

private theorem pointFrame_det (b : ℕ) : (pointFrame b).det ≠ 0 := by
  have he : (pointMatrix (boundaryFrame b)).det = pointEval (boundaryFrame b).det :=
    (pointEval.map_det (boundaryFrame b)).symm
  have hs : magnitudeSign b ≠ 0 := by
    intro h
    have h' := sign_square b
    simp [h] at h'
  rw [pointFrame, Matrix.det_mul, he, boundaryFrame_det_eq]
  apply mul_ne_zero
  · simp only [map_mul, map_neg, map_add, map_pow, map_one, point_T]
    exact mul_ne_zero (neg_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ point_pos.ne'))
        (by rw [zpow_neg_one]; positivity))) (zpow_ne_zero _ point_pos.ne')
  · simpa [pointGauge, Matrix.det_fin_three] using hs

private theorem sign_cases (s : ℤ) (h : s*s=1) : s=1 ∨ s= -1 := by
  have hf : (s-1)*(s+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h | h <;> omega

private theorem point_gauge_interpreted (s a : ℤ) (hs : s*s=1) (k : ℕ) (d : ℤ) :
    pointMatrix (laurentVarying s k d) * pointGauge a =
      ((s : ℚ)*(1+x)) • (pointGauge s * transfer ((↑(s*a) : ℚ)*x^d) k) := by
  have hp : pointEval (runPower k).toLaurent = x^(3*k) := by
    rw [point_pol, runPower, map_pow, atPoint_X]
  rcases sign_cases s hs with rfl | rfl <;> apply Matrix.ext
  all_goals
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [pointMatrix, laurentVarying, pointGauge, transfer, xiAt, etaAt, normalized,
        vLoss, vGain, hp, point_pol, point_t, point_T, Matrix.mul_apply,
        Fin.sum_univ_three, smul_eq_mul] <;>
      norm_num <;> ring

private theorem point_smul (c : R) (q : M) :
    pointMatrix (c • q) = pointEval c • pointMatrix q := by
  ext i j
  simp [pointMatrix, smul_eq_mul]

/-- Incoming Laurent cost in action order. -/
def incomingCost (previous b k : ℕ) : ℤ := 1+(previous : ℤ)-(b : ℤ)+3*(k : ℤ)

/-- Magnitudes of the same parity may change freely. A change of parity
requires incoming cost at least one. -/
def PointAdmissible (previous b k : ℕ) : Prop :=
  magnitudeSign b = magnitudeSign previous ∨ 1 ≤ incomingCost previous b k

private def coupling (previous b k : ℕ) : ℚ :=
  (↑(magnitudeSign b*magnitudeSign previous) : ℚ) * x^(incomingCost previous b k)

private theorem coupling_lower (previous b k : ℕ) (h : PointAdmissible previous b k) :
    -x ≤ coupling previous b k := by
  have hp := zpow_pos point_pos (incomingCost previous b k)
  rcases h with hsame | hcost
  · unfold coupling
    rw [hsame, sign_square, Int.cast_one, one_mul]
    exact le_trans (neg_nonpos.mpr point_pos.le) hp.le
  · have hle := zpow_le_zpow_right_of_le_one₀ point_pos point_le_one hcost
    rw [zpow_one] at hle
    have hs : (magnitudeSign b*magnitudeSign previous)*(magnitudeSign b*magnitudeSign previous)=1 := by
      calc
        _ = (magnitudeSign b*magnitudeSign b)*(magnitudeSign previous*magnitudeSign previous) := by ring
        _ = _ := by rw [sign_square, sign_square, one_mul]
    rcases sign_cases _ hs with hsign | hsign
    · unfold coupling
      rw [hsign, Int.cast_one, one_mul]
      exact le_trans (neg_nonpos.mpr point_pos.le) hp.le
    · unfold coupling
      rw [hsign, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact neg_le_neg hle

private theorem point_step (previous b k : ℕ) :
    ((-x)^(2*k+1)) • (pointMatrix (reverse (run b k)) * pointFrame previous) =
      pointFrame b * transfer (coupling previous b k) k := by
  have hC (n : ℤ) : atPoint (C n) = (n : ℚ) := Polynomial.eval₂_C _ _
  have hpar : Odd (2*k+1) := ⟨k, by omega⟩
  have hscalar : pointEval ((X^(2*k+1)*correction b).toLaurent) =
      ((magnitudeSign b : ℚ)*(1+x))*(-x)^(2*k+1) := by
    rw [point_pol, correction]
    simp only [map_mul, map_add, map_pow, map_one, atPoint_X, hC, Int.cast_neg, hpar.neg_pow]
    ring
  have h := congrArg pointMatrix (laurent_varying_interpreted previous b k
    (incomingCost previous b k) rfl)
  rw [point_smul, hscalar, map_mul pointMatrix, map_mul pointMatrix] at h
  have h' := congrArg (fun q : QMatrix => q * pointGauge (magnitudeSign previous)) h
  rw [Matrix.smul_mul, mul_assoc (pointMatrix (reverse (run b k))),
    mul_assoc (pointMatrix (boundaryFrame b)),
    point_gauge_interpreted _ _ (sign_square b), Matrix.mul_smul,
    ← mul_assoc (pointMatrix (boundaryFrame b)), ← smul_smul] at h'
  have hne : (magnitudeSign b : ℚ)*(1+x) ≠ 0 := by
    apply mul_ne_zero _ (by positivity)
    have hz : (magnitudeSign b : ℚ)*(magnitudeSign b : ℚ) = 1 := by
      rw [← Int.cast_mul, sign_square, Int.cast_one]
    intro hzero
    simp [hzero] at hz
  exact smul_right_injective QMatrix hne h'

/-- A list of intervals whose successive boundaries satisfy the rational
cone criterion. Intervals are listed in written matrix order. -/
inductive PointProfile : ℕ → List (ℕ × ℕ) → ℕ → Prop where
  | nil (b : ℕ) : PointProfile b [] b
  | cons {start previous b k : ℕ} {rest : List (ℕ × ℕ)}
      (tail : PointProfile start rest previous) (h : PointAdmissible previous b k) :
      PointProfile start ((b,k)::rest) b

private def PointCertificate (start finish : ℕ) (raw : M) (order : ℕ) (q : QMatrix) : Prop :=
  ((-x)^order) • (pointMatrix (reverse raw) * pointFrame start) = pointFrame finish * q

private theorem PointCertificate.mul {start middle finish : ℕ} {a b : M} {d e : ℕ}
    {p q : QMatrix} (outer : PointCertificate middle finish b e q)
    (inner : PointCertificate start middle a d p) :
    PointCertificate start finish (b*a) (e+d) (q*p) := by
  unfold PointCertificate at *
  rw [pow_add, ← smul_smul, map_mul, map_mul, mul_assoc, ← Matrix.mul_smul, inner,
    ← mul_assoc (pointMatrix (reverse b)), ← Matrix.smul_mul, outer, mul_assoc]

private theorem profile_at_point {start finish : ℕ} {intervals : List (ℕ × ℕ)}
    (h : PointProfile start intervals finish) :
    ∃ q : QMatrix,
      PointCertificate start finish ((intervals.map (fun p => run p.1 p.2)).prod)
        (intervals.map intervalOrder).sum q ∧
      ∀ v, inCone v →
        let out := q *ᵥ v
        let weight := pointPower (intervals.map intervalOrder).sum*v 0
        inCone out ∧ weight≤out 0 ∧ (intervals≠[] → weight<out 0) := by
  induction h with
  | nil =>
    refine ⟨1,by simp [PointCertificate], ?_⟩
    intro v hv
    simpa [pointPower] using hv
  | @cons previous b k rest htail hstep ih =>
    obtain ⟨q,hq,hv⟩ := ih
    refine ⟨transfer (coupling previous b k) k*q, ?_, ?_⟩
    · have hs : PointCertificate previous b (run b k) (intervalOrder (b,k))
          (transfer (coupling previous b k) k) := point_step previous b k
      exact hs.mul hq
    · intro v hc
      rw [← Matrix.mulVec_mulVec]
      obtain ⟨hcone,hbound,_⟩ := hv v hc
      obtain ⟨hcone',hgain⟩ := transfer_preserves _ _ (coupling_lower previous b k hstep)
        (q *ᵥ v) hcone
      have hpre : 0 ≤ pointPower (2*k+1) := pow_nonneg point_pos.le _
      have hmul := (mul_le_mul_of_nonneg_left hbound hpre).trans_lt hgain
      have hlt : pointPower ((((b,k)::rest).map intervalOrder).sum)*v 0 <
          (transfer (coupling previous b k) k *ᵥ (q *ᵥ v)) 0 := by
        simpa only [List.map_cons, List.sum_cons, intervalOrder, pointPower, pow_add,
          mul_assoc] using hmul
      exact ⟨hcone',hlt.le,fun _ => hlt⟩

/-- Every nonempty closed profile satisfying the rational cone criterion
is detected by specialization at `t = 10`. -/
theorem point_raw_ne_one (b : ℕ) (intervals : List (ℕ × ℕ))
    (hne : intervals≠[]) (h : PointProfile b intervals b) :
    ((intervals.map (fun p => run p.1 p.2)).prod)≠1 := by
  obtain ⟨q,hq,hcone⟩ := profile_at_point h
  let d := (intervals.map intervalOrder).sum
  have hseed : inCone (![1,0,0] : Vector) := by norm_num [inCone]
  have hstrict := (hcone _ hseed).2.2 hne
  intro hid
  have heq : pointFrame b * q = pointFrame b * (((-x)^d) • (1 : QMatrix)) := by
    unfold PointCertificate at hq
    simpa only [hid, map_one, one_mul, Matrix.mul_smul, mul_one, d] using hq.symm
  have heq' := congrArg (fun A : QMatrix => (pointFrame b).adjugate*A) heq
  simp only [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul] at heq'
  have hqFinal := smul_right_injective QMatrix (pointFrame_det b) heq'
  rw [hqFinal] at hstrict
  have hp : (-x)^d ≤ pointPower d := by
    calc
      _ ≤ |(-x)^d| := le_abs_self _
      _ = _ := by rw [abs_pow, abs_neg, abs_of_nonneg point_pos.le, pointPower]
  apply not_lt_of_ge hp
  simpa [d, Matrix.smul_mulVec] using hstrict

theorem point_fold_ne_one_of_rotation (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator≠b.generator))
    (b : ℕ) (intervals : List (ℕ × ℕ)) (hne : intervals≠[])
    (h : PointProfile b intervals b)
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals)) :
    rho (foldFree (signedSyllableWord (x::xs)))≠1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [varyingTurns_matrix]
  exact point_raw_ne_one b intervals hne h

end

end Burau4.ExteriorOddEndpoint
