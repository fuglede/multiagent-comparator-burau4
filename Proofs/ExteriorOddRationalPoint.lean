import Proofs.ExteriorOddEndpointVarying
import Mathlib.Tactic.Linarith

/-! A shared rational cone for the two specializations with `|t| = 10`. -/

namespace Burau4.ExteriorOddEndpoint

open CubePingPong Polynomial LaurentPolynomial
open scoped Matrix

noncomputable section

private abbrev radius : ℚ := 1/10
private abbrev QMatrix := Matrix (Fin 3) (Fin 3) ℚ
private abbrev Vector := Fin 3 → ℚ

private theorem radius_pos : 0 < radius := by norm_num
private theorem radius_le_one : radius ≤ 1 := by norm_num

private theorem point_cases {z : ℚ} (hz : |z|=radius) : z=radius ∨ z= -radius := by
  rcases le_total 0 z with h | h
  · exact Or.inl (by simpa [abs_of_nonneg h] using hz)
  · exact Or.inr (by simpa [abs_of_nonpos h, neg_eq_iff_eq_neg] using hz)

private def pointEval (z : ℚˣ) : R →+* ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℚ) z

private def pointMatrix (z : ℚˣ) : M →+* QMatrix := (pointEval z).mapMatrix

private def atPoint (z : ℚ) : Polynomial ℤ →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) z

private theorem point_T (z : ℚˣ) (d : ℤ) : pointEval z (T d) = (z : ℚ)^d := by
  simp [pointEval, LaurentPolynomial.eval₂_T]

private theorem point_t (z : ℚˣ) : pointEval z t = z := by
  change pointEval z (T 1) = z
  rw [point_T, zpow_one]

private theorem point_pol (z : ℚˣ) (p : Polynomial ℤ) : pointEval z p.toLaurent = atPoint z p :=
  LaurentPolynomial.eval₂_toLaurent _ _ p

private theorem atPoint_X (z : ℚ) : atPoint z X = z := Polynomial.eval₂_X _ _

private def normalized (z : ℚ) (p : Polynomial ℤ) : ℚ := atPoint z p/(1+z)

private theorem interpolate (z : ℚ) (a b c : Polynomial ℤ) :
    normalized z (b+(a-b)*c) =
      normalized z b+(normalized z a-normalized z b)*atPoint z c := by
  simp only [normalized, map_add, map_mul, map_sub, div_eq_mul_inv]
  ring

private def rowDeviation (z center : ℚ) (p : Polynomial ℤ × Polynomial ℤ) : ℚ :=
  |normalized z p.2-center|+|normalized z p.1-normalized z p.2|

private theorem row_deviation_step {z : ℚ} (hz : |z|=radius) (center : ℚ)
    (base : Polynomial ℤ × Polynomial ℤ) (k : ℕ) :
    rowDeviation z center (row base (k+1)) ≤ rowDeviation z center (row base k) := by
  let a := normalized z (row base k).1
  let b := normalized z (row base k).2
  have hd : rowDeviation z center (row base (k+1)) =
      |(b-center)+(a-b)*(z-z^2)|+|(a-b)*z^3| := by
    simp only [rowDeviation, row, interpolate, map_add, map_sub, map_pow, atPoint_X]
    change |b+(a-b)*(z-z^2)-center|+
      |b+(a-b)*(z-z^2+z^3)-(b+(a-b)*(z-z^2))| = _
    rw [show b+(a-b)*(z-z^2)-center=(b-center)+(a-b)*(z-z^2) by ring,
      show b+(a-b)*(z-z^2+z^3)-(b+(a-b)*(z-z^2))=(a-b)*z^3 by ring]
  have hc : |z-z^2|+|z^3| ≤ 1 := by
    rcases point_cases hz with rfl | rfl <;> norm_num
  rw [hd, rowDeviation]
  change |(b-center)+(a-b)*(z-z^2)|+|(a-b)*z^3| ≤ |b-center|+|a-b|
  calc
    _ ≤ |b-center|+|(a-b)*(z-z^2)|+|(a-b)*z^3| :=
      add_le_add_left (abs_add_le (b-center) ((a-b)*(z-z^2))) _
    _ = |b-center|+|a-b| * (|z-z^2|+|z^3|) := by rw [abs_mul, abs_mul]; ring
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hc) _

private theorem row_deviation {z : ℚ} (hz : |z|=radius) (center : ℚ)
    (base : Polynomial ℤ × Polynomial ℤ) (start steps : ℕ) :
    rowDeviation z center (row base (start+steps)) ≤ rowDeviation z center (row base start) := by
  induction steps with
  | zero => exact le_rfl
  | succ k ih => exact (row_deviation_step hz center base (start+k)).trans ih

private theorem abs_first_deviation (z center : ℚ) (p : Polynomial ℤ × Polynomial ℤ) :
    |normalized z p.1-center| ≤ rowDeviation z center p := by
  unfold rowDeviation
  exact (abs_sub_le (normalized z p.1) (normalized z p.2) center).trans_eq (add_comm _ _)

private def bounded (y : ℚ) : Prop := (7/8 : ℚ) ≤ y ∧ y ≤ 9/8

private theorem row_bounds {z : ℚ} (hz : |z|=radius) (base : Polynomial ℤ × Polynomial ℤ)
    (h : rowDeviation z 1 base ≤ 1/8) (k : ℕ) :
    bounded (normalized z (row base k).1) := by
  have h' : rowDeviation z 1 (row base k) ≤ rowDeviation z 1 base := by
    simpa only [zero_add, row] using row_deviation hz 1 base 0 k
  have hdev := (abs_first_deviation z 1 (row base k)).trans (h'.trans h)
  obtain ⟨hl,hu⟩ := abs_le.mp hdev
  exact ⟨by linarith, by linarith⟩

private def xiAt (z : ℚ) (k : ℕ) : ℚ := normalized z (xi k).1
private def etaAt (z : ℚ) (k : ℕ) : ℚ := normalized z (eta k).1

private theorem xi_bounds {z : ℚ} (hz : |z|=radius) (k : ℕ) : bounded (xiAt z k) := by
  apply row_bounds hz (1-X^4,1+X^3) _ k
  rcases point_cases hz with rfl | rfl <;> norm_num [rowDeviation, normalized, atPoint]

private theorem eta_bounds {z : ℚ} (hz : |z|=radius) (k : ℕ) : bounded (etaAt z k) := by
  apply row_bounds hz (1+X^3,1-X^2) _ k
  rcases point_cases hz with rfl | rfl <;> norm_num [rowDeviation, normalized, atPoint]

private def negativeBounded (v : ℚ) : Prop := (1098/1000 : ℚ) ≤ v ∧ v ≤ 1112/1000

private theorem negative_row_bounds (base : Polynomial ℤ × Polynomial ℤ)
    (h₀ : negativeBounded (normalized (-radius) base.1))
    (h₁ : rowDeviation (-radius) (221/200) (row base 1) ≤ 7/1000) (k : ℕ) :
    negativeBounded (normalized (-radius) (row base k).1) := by
  cases k with
  | zero => exact h₀
  | succ k =>
    rw [add_comm k 1]
    have h := row_deviation (z := -radius) (by norm_num) (221/200) base 1 k
    obtain ⟨hl,hu⟩ := abs_le.mp ((abs_first_deviation _ _ _).trans (h.trans h₁))
    exact ⟨by linarith, by linarith⟩

private theorem negative_xi_bounds (k : ℕ) : negativeBounded (xiAt (-radius) k) := by
  apply negative_row_bounds (1-X^4,1+X^3) _ _ k
  · norm_num [negativeBounded, normalized, atPoint]
  · norm_num [rowDeviation, row, normalized, atPoint]

private theorem negative_eta_bounds (k : ℕ) : negativeBounded (etaAt (-radius) k) := by
  apply negative_row_bounds (1+X^3,1-X^2) _ _ k
  · norm_num [negativeBounded, normalized, atPoint]
  · norm_num [rowDeviation, row, normalized, atPoint]

private def vLoss (z : ℚ) (k : ℕ) : ℚ := z^2*z^(3*k)
private def vGain (z : ℚ) (k : ℕ) : ℚ := z^3*z^(3*k)

private theorem point_power_bound {z : ℚ} (hz : |z|=radius) (p k : ℕ) :
    |z^p*z^(3*k)| ≤ radius^p := by
  rw [abs_mul, abs_pow, abs_pow, hz]
  exact mul_le_of_le_one_right (pow_nonneg radius_pos.le _) (pow_le_one₀ radius_pos.le radius_le_one)

def pointTransfer (z r : ℚ) (k : ℕ) : QMatrix :=
  !![etaAt z k,r,-vLoss z k; xiAt z k,0,vGain z k; 0,r,0]

private theorem point_denominator_ne_zero (z : ℚ) : 1+z+z^2 ≠ 0 := by
  have h : 0 < 1+z+z^2 := by nlinarith [sq_nonneg (z+1/2)]
  exact h.ne'

private theorem xi_add_z_eta {z : ℚ} (hz : 1+z ≠ 0) (k : ℕ) :
    xiAt z k+z*etaAt z k = 1 := by
  have h := congrArg (atPoint z) (xi_add_X_eta k).1
  simp only [map_one,map_add,map_mul,atPoint_X] at h
  rw [xiAt,etaAt,normalized,normalized,← mul_div_assoc,← add_div,h,div_self hz]

private theorem etaAt_exact {z : ℚ} (hz : 1+z ≠ 0) (k : ℕ) :
    etaAt z k = 1/(1+z+z^2)+(1+z^2)/(1+z+z^2)*vLoss z k := by
  have h := congrArg (atPoint z) (eta_closed_form k)
  simp only [runPower,map_one,map_add,map_mul,map_pow,atPoint_X] at h
  have hd := point_denominator_ne_zero z
  rw [etaAt,normalized,div_eq_iff hz,vLoss]
  field_simp [hd]
  linear_combination h

private theorem xiAt_exact {z : ℚ} (hz : 1+z ≠ 0) (k : ℕ) :
    xiAt z k = (1+z^2)/(1+z+z^2)-z*((1+z^2)/(1+z+z^2))*vLoss z k := by
  rw [show xiAt z k = 1-z*etaAt z k by linarith only [xi_add_z_eta hz k],etaAt_exact hz k]
  field_simp [point_denominator_ne_zero z]
  ring

/-- One involutory coordinate change puts every transfer at a fixed
rational parameter into the same matrix times a diagonal matrix. -/
theorem pointTransfer_common_matrix {z : ℚ} (hz : 1+z ≠ 0) (r : ℚ) (k : ℕ) :
    let a := 1/(1+z+z^2)
    let b := (1+z^2)/(1+z+z^2)
    let gauge : QMatrix := !![1,0,0; 0,1,0; b,0,-1]
    let common : QMatrix := !![a,1,1; b,0,-z; b*a,b-1,b]
    gauge*gauge = 1 ∧
      gauge*pointTransfer z r k*gauge = common*Matrix.diagonal ![1,r,z^(3*k+2)] := by
  have hvg : vGain z k = z*vLoss z k := by simp only [vGain,vLoss]; ring
  have hvl : vLoss z k = z^(3*k+2) := by rw [vLoss,pow_add,mul_comm]
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pointTransfer,etaAt_exact hz,xiAt_exact hz,hvg,hvl,
        Matrix.mul_apply,Matrix.diagonal,Fin.sum_univ_three] <;> ring

private def inCone (w : Vector) : Prop :=
  0 < w 0 ∧ 0 ≤ w 1 ∧ w 1 ≤ 2*w 0 ∧ |w 2| ≤ w 0

private theorem transfer_mulVec (z r : ℚ) (k : ℕ) (w : Vector) :
    pointTransfer z r k *ᵥ w =
      ![etaAt z k*w 0+r*w 1-vLoss z k*w 2, xiAt z k*w 0+vGain z k*w 2, r*w 1] := by
  ext i
  fin_cases i <;> simp [pointTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg,
    neg_mul]

/-- The output coordinates recover the previous first coordinate by a
linear form independent of the incoming cost and run index. -/
theorem pointTransfer_previous_first {z : ℚ} (hz : 1+z ≠ 0) (r : ℚ) (k : ℕ)
    (w : Vector) :
    let out := pointTransfer z r k *ᵥ w
    out 1+z*(out 0-out 2) = w 0 := by
  have hvg : vGain z k = z*vLoss z k := by simp only [vGain,vLoss]; ring
  dsimp only
  rw [transfer_mulVec,hvg]
  change xiAt z k*w 0+(z*vLoss z k)*w 2+
    z*(etaAt z k*w 0+r*w 1-vLoss z k*w 2-r*w 1) = w 0
  calc
    _ = (xiAt z k+z*etaAt z k)*w 0 := by ring
    _ = _ := by rw [xi_add_z_eta hz,one_mul]

/-- Sharper signed first-coordinate bounds at the negative point. They
remain valid when the absolute third coordinate exceeds the first. -/
theorem negative_transfer_bounds (r : ℚ) (k : ℕ) (w : Vector) (hu : 0 ≤ w 0) :
    let out := pointTransfer (-(1/10 : ℚ)) r k *ᵥ w
    (1098/1000 : ℚ)*w 0-(1/100 : ℚ)*|w 2| ≤ out 0-r*w 1 ∧
    out 0-r*w 1 ≤ (1112/1000 : ℚ)*w 0+(1/100 : ℚ)*|w 2| ∧
    |out 1| ≤ (1112/1000 : ℚ)*w 0+(1/1000 : ℚ)*|w 2| ∧ out 2 = r*w 1 := by
  have hz : |-radius|=radius := abs_neg _ |>.trans (abs_of_pos radius_pos)
  have hcross (p : ℕ) : |(-radius)^p*(-radius)^(3*k)*w 2| ≤ radius^p*|w 2| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (point_power_bound hz p k) (abs_nonneg _)
  have hc : |vLoss (-radius) k*w 2| ≤ (1/100 : ℚ)*|w 2| := by
    simpa only [vLoss, show radius^2 = (1/100 : ℚ) by norm_num] using hcross 2
  have hg : |vGain (-radius) k*w 2| ≤ (1/1000 : ℚ)*|w 2| := by
    simpa only [vGain, show radius^3 = (1/1000 : ℚ) by norm_num] using hcross 3
  obtain ⟨hl,hh⟩ := negative_eta_bounds k
  obtain ⟨hξl,hξh⟩ := negative_xi_bounds k
  have hηl := mul_le_mul_of_nonneg_right hl hu
  have hηh := mul_le_mul_of_nonneg_right hh hu
  have hξh' := mul_le_mul_of_nonneg_right hξh hu
  have hξ0 : 0 ≤ xiAt (-radius) k := by linarith
  obtain ⟨hc₀,hc₁⟩ := abs_le.mp hc
  have hb := abs_add_le (xiAt (-radius) k*w 0) (vGain (-radius) k*w 2)
  rw [abs_of_nonneg (mul_nonneg hξ0 hu)] at hb
  dsimp only
  rw [transfer_mulVec]
  change _ ≤ etaAt (-radius) k*w 0+r*w 1-vLoss (-radius) k*w 2-r*w 1 ∧
    etaAt (-radius) k*w 0+r*w 1-vLoss (-radius) k*w 2-r*w 1 ≤ _ ∧
    |xiAt (-radius) k*w 0+vGain (-radius) k*w 2| ≤ _ ∧ r*w 1 = r*w 1
  exact ⟨by linarith only [hηl,hc₁], by linarith only [hηh,hc₀],
    by linarith only [hb,hg,hξh'], rfl⟩

private theorem abs_affine_bounds (a c u v lower upper cap : ℚ)
    (hl : 0 ≤ lower) (ha₀ : lower ≤ a) (ha₁ : a ≤ upper)
    (hc : |c| ≤ cap) :
    lower * |u|-cap * |v| ≤ |a*u+c*v| ∧ |a*u+c*v| ≤ upper * |u|+cap * |v| := by
  have ha := hl.trans ha₀
  have hcv : |c*v| ≤ cap * |v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg v)
  have h₀ := abs_sub_abs_le_abs_add (a*u) (c*v)
  have h₁ := abs_add_le (a*u) (c*v)
  rw [abs_mul, abs_of_nonneg ha] at h₀ h₁
  exact ⟨by linarith only [h₀,hcv,mul_le_mul_of_nonneg_right ha₀ (abs_nonneg u)],
    by linarith only [h₁,hcv,mul_le_mul_of_nonneg_right ha₁ (abs_nonneg u)]⟩

/-- Bounds on the first coordinate independent of the coupling and on the
second coordinate. The bounds retain the size of the third input. -/
theorem pointTransfer_centered_bounds {z : ℚ} (hz : |z| = (1/10 : ℚ)) (r : ℚ) (k : ℕ)
    (w : Vector) :
    let out := pointTransfer z r k *ᵥ w
    (7/8 : ℚ) * |w 0|-(1/100 : ℚ) * |w 2| ≤ |out 0-r*w 1| ∧
    |out 0-r*w 1| ≤ (9/8 : ℚ) * |w 0|+(1/100 : ℚ) * |w 2| ∧
    (7/8 : ℚ) * |w 0|-(1/1000 : ℚ) * |w 2| ≤ |out 1| ∧
    |out 1| ≤ (9/8 : ℚ) * |w 0|+(1/1000 : ℚ) * |w 2| ∧ out 2 = r*w 1 := by
  have hc : |-vLoss z k| ≤ (1/100 : ℚ) := by
    simpa only [vLoss, abs_neg, show radius^2 = (1/100 : ℚ) by norm_num] using
      point_power_bound hz 2 k
  have hg : |vGain z k| ≤ (1/1000 : ℚ) := by
    simpa only [vGain, show radius^3 = (1/1000 : ℚ) by norm_num] using
      point_power_bound hz 3 k
  obtain ⟨hη₀,hη₁⟩ := eta_bounds hz k
  obtain ⟨hξ₀,hξ₁⟩ := xi_bounds hz k
  obtain ⟨ha₀,ha₁⟩ := abs_affine_bounds _ _ _ _ _ _ _ (by norm_num) hη₀ hη₁ hc
  obtain ⟨hb₀,hb₁⟩ := abs_affine_bounds _ _ _ _ _ _ _ (by norm_num) hξ₀ hξ₁ hg
  dsimp only
  rw [transfer_mulVec]
  let a := etaAt z k*w 0+r*w 1-vLoss z k*w 2-r*w 1
  let b := xiAt z k*w 0+vGain z k*w 2
  change _ ≤ |a| ∧ |a| ≤ _ ∧ _ ≤ |b| ∧ |b| ≤ _ ∧ r*w 1 = r*w 1
  rw [show a = etaAt z k*w 0+(-vLoss z k)*w 2 by dsimp [a]; ring]
  exact ⟨ha₀,ha₁,hb₀,hb₁,rfl⟩

/-- Signed estimates for a nonnegative first coordinate in the symmetric cone. -/
theorem signed_centered_transfer_bounds {z : ℚ} (hz : |z| = (1/10 : ℚ)) (r : ℚ) (k : ℕ)
    (w : Vector) (hu : 0 ≤ w 0) (hv : |w 2| ≤ 2*w 0) :
    let out := pointTransfer z r k *ᵥ w
    (171/200 : ℚ)*w 0 ≤ out 0-r*w 1 ∧ out 0-r*w 1 ≤ (229/200 : ℚ)*w 0 ∧
    (873/1000 : ℚ)*w 0 ≤ out 1 ∧ |out 1| ≤ (1127/1000 : ℚ)*w 0 ∧
    out 2 = r*w 1 := by
  have hcross (p : ℕ) : |z^p*z^(3*k)*w 2| ≤ radius^p*|w 2| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (point_power_bound hz p k) (abs_nonneg _)
  have hc : |vLoss z k*w 2| ≤ (1/100 : ℚ)*|w 2| := by
    simpa only [vLoss, show radius^2 = (1/100 : ℚ) by norm_num] using hcross 2
  have hg : |vGain z k*w 2| ≤ (1/1000 : ℚ)*|w 2| := by
    simpa only [vGain, show radius^3 = (1/1000 : ℚ) by norm_num] using hcross 3
  obtain ⟨hη₀,hη₁⟩ := eta_bounds hz k
  obtain ⟨hξ₀,hξ₁⟩ := xi_bounds hz k
  obtain ⟨hc₀,hc₁⟩ := abs_le.mp hc
  have hg₀ := (abs_le.mp hg).1
  have hY := abs_add_le (xiAt z k*w 0) (vGain z k*w 2)
  rw [abs_of_nonneg (mul_nonneg (by linarith only [hξ₀]) hu)] at hY
  dsimp only
  rw [transfer_mulVec]
  change _ ≤ etaAt z k*w 0+r*w 1-vLoss z k*w 2-r*w 1 ∧
    etaAt z k*w 0+r*w 1-vLoss z k*w 2-r*w 1 ≤ _ ∧
    _ ≤ xiAt z k*w 0+vGain z k*w 2 ∧ |xiAt z k*w 0+vGain z k*w 2| ≤ _ ∧ r*w 1 = r*w 1
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right hη₀ hu,hc₁,hv],
    by linarith only [mul_le_mul_of_nonneg_right hη₁ hu,hc₀,hv],
    by linarith only [mul_le_mul_of_nonneg_right hξ₀ hu,hg₀,hv],
    by linarith only [hY,mul_le_mul_of_nonneg_right hξ₁ hu,hg,hv], rfl⟩

/-- Bounds for the symmetric cone in which the third absolute coordinate
is at most twice the first. -/
theorem centered_transfer_bounds {z : ℚ} (hz : |z|=(1/10 : ℚ)) (r : ℚ) (k : ℕ)
    (w : Vector) (hv : |w 2| ≤ 2*|w 0|) :
    let out := pointTransfer z r k *ᵥ w
    (171/200 : ℚ)*|w 0| ≤ |out 0-r*w 1| ∧
    |out 0-r*w 1| ≤ (229/200 : ℚ)*|w 0| ∧
    (873/1000 : ℚ)*|w 0| ≤ |out 1| ∧ |out 1| ≤ (1127/1000 : ℚ)*|w 0| ∧
    out 2 = r*w 1 := by
  obtain ⟨ha₀,ha₁,hb₀,hb₁,hh⟩ := pointTransfer_centered_bounds hz r k w
  dsimp only
  exact ⟨by linarith only [ha₀,hv], by linarith only [ha₁,hv],
    by linarith only [hb₀,hv], by linarith only [hb₁,hv], hh⟩

private theorem transfer_preserves {z : ℚ} (hz : |z|=radius) (r : ℚ) (k : ℕ) (hr : -radius ≤ r)
    (w : Vector) (hw : inCone w) :
    let y := pointTransfer z r k *ᵥ w
    inCone y ∧ radius^(2*k+1)*w 0 < y 0 := by
  obtain ⟨hu,hy₀,hy₁,hv⟩ := hw
  obtain ⟨hξ₀,hξ₁⟩ := xi_bounds hz k
  obtain ⟨hη₀,_⟩ := eta_bounds hz k
  let out := etaAt z k*w 0+r*w 1-vLoss z k*w 2
  let outY := xiAt z k*w 0+vGain z k*w 2
  have hry : -(1/5 : ℚ)*w 0 ≤ r*w 1 := by
    have h := mul_le_mul_of_nonneg_right hr hy₀
    norm_num at h
    linarith
  have hη := mul_le_mul_of_nonneg_right hη₀ hu.le
  have hLoss : |vLoss z k| ≤ (1/100 : ℚ) := by
    unfold vLoss
    simpa only [show radius^2 = (1/100 : ℚ) by norm_num] using point_power_bound hz 2 k
  have hGain : |vGain z k| ≤ (1/1000 : ℚ) := by
    unfold vGain
    simpa only [show radius^3 = (1/1000 : ℚ) by norm_num] using point_power_bound hz 3 k
  have hLossProduct : vLoss z k*w 2 ≤ (1/100 : ℚ)*w 0 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hLoss hv (abs_nonneg _) (by norm_num)
  have hGainProduct : |vGain z k*w 2| ≤ (1/1000 : ℚ)*w 0 := by
    rw [abs_mul]
    exact mul_le_mul hGain hv (abs_nonneg _) (by norm_num)
  obtain ⟨hGmin,hGmax⟩ := abs_le.mp hGainProduct
  have hout : (133/200 : ℚ)*w 0 ≤ out := by dsimp [out]; linarith
  have hYmin : (437/500 : ℚ)*w 0 ≤ outY := by
    dsimp [outY]
    linarith [mul_le_mul_of_nonneg_right hξ₀ hu.le]
  have hYmax : outY ≤ (563/500 : ℚ)*w 0 := by
    dsimp [outY]
    linarith [mul_le_mul_of_nonneg_right hξ₁ hu.le]
  have hgain : radius^(2*k+1) ≤ radius := by
    rw [pow_succ']
    exact mul_le_of_le_one_right radius_pos.le (pow_le_one₀ radius_pos.le radius_le_one)
  rw [transfer_mulVec]
  change (0<out ∧ 0≤outY ∧ outY≤2*out ∧ |r*w 1|≤out) ∧
    radius^(2*k+1)*w 0<out
  refine ⟨⟨by linarith, by linarith, by linarith, abs_le.mpr ⟨by linarith, ?_⟩⟩, ?_⟩
  · dsimp [out]
    linarith
  · have h := mul_le_mul_of_nonneg_right hgain hu.le
    norm_num at h
    linarith

private def pointGauge (s : ℤ) : QMatrix := !![0,-(s : ℚ),0; 1,0,0; 0,0,1]

private def pointFrame (z : ℚˣ) (b : ℕ) : QMatrix :=
  pointMatrix z (boundaryFrame b) * pointGauge (magnitudeSign b)

private theorem one_add_ne_zero {z : ℚ} (hz : |z|=radius) : 1+z ≠ 0 := by
  rcases point_cases hz with rfl | rfl <;> norm_num

private theorem pointFrame_det (z : ℚˣ) (hz : |(z : ℚ)|=radius) (b : ℕ) :
    (pointFrame z b).det ≠ 0 := by
  have he : (pointMatrix z (boundaryFrame b)).det = pointEval z (boundaryFrame b).det :=
    ((pointEval z).map_det (boundaryFrame b)).symm
  have hs : magnitudeSign b ≠ 0 := by
    intro h
    have h' := sign_square b
    simp [h] at h'
  rw [pointFrame, Matrix.det_mul, he, boundaryFrame_det_eq]
  apply mul_ne_zero
  · have hz' : 1+(z : ℚ)^(-1 : ℤ) ≠ 0 := by
      rcases point_cases hz with h | h <;> rw [h] <;> norm_num
    simp only [map_mul, map_neg, map_add, map_pow, map_one, point_T]
    exact mul_ne_zero (neg_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ z.ne_zero)) hz')) (zpow_ne_zero _ z.ne_zero)
  · simpa [pointGauge, Matrix.det_fin_three] using hs

private theorem sign_cases (s : ℤ) (h : s*s=1) : s=1 ∨ s= -1 := by
  have hf : (s-1)*(s+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h | h <;> omega

private theorem point_gauge_interpreted (z : ℚˣ) (hz : |(z : ℚ)|=radius)
    (s a : ℤ) (hs : s*s=1) (k : ℕ) (d : ℤ) :
    pointMatrix z (laurentVarying s k d) * pointGauge a =
      ((s : ℚ)*(1+(z : ℚ))) • (pointGauge s * pointTransfer z ((↑(s*a) : ℚ)*(z : ℚ)^d) k) := by
  have hp : pointEval z (runPower k).toLaurent = (z : ℚ)^(3*k) := by
    rw [point_pol, runPower, map_pow, atPoint_X]
  rcases sign_cases s hs with rfl | rfl <;> apply Matrix.ext
  all_goals
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [pointMatrix, laurentVarying, pointGauge, pointTransfer, xiAt, etaAt, normalized,
        vLoss, vGain, hp, point_pol, point_t, point_T, Matrix.mul_apply,
        Fin.sum_univ_three, smul_eq_mul] <;>
      field_simp [one_add_ne_zero hz] <;> ring

private theorem point_smul (z : ℚˣ) (c : R) (q : M) :
    pointMatrix z (c • q) = pointEval z c • pointMatrix z q := by
  ext i j
  simp [pointMatrix, smul_eq_mul]

/-- Incoming Laurent cost in action order. -/
def incomingCost (previous b k : ℕ) : ℤ := 1+(previous : ℤ)-(b : ℤ)+3*(k : ℤ)

/-- The signed coupling between consecutive boundary frames. The variable
is the inverse of the original Burau parameter. -/
def pointCoupling (z : ℚ) (previous b k : ℕ) : ℚ :=
  (↑(magnitudeSign b*magnitudeSign previous) : ℚ) * z^(incomingCost previous b k)

private theorem point_step (z : ℚˣ) (hz : |(z : ℚ)|=radius) (previous b k : ℕ) :
    ((-(z : ℚ))^(2*k+1)) • (pointMatrix z (reverse (run b k)) * pointFrame z previous) =
      pointFrame z b * pointTransfer z (pointCoupling z previous b k) k := by
  have hC (n : ℤ) : atPoint z (C n) = (n : ℚ) := Polynomial.eval₂_C _ _
  have hpar : Odd (2*k+1) := ⟨k, by omega⟩
  have hscalar : pointEval z ((X^(2*k+1)*correction b).toLaurent) =
      ((magnitudeSign b : ℚ)*(1+(z : ℚ)))*(-(z : ℚ))^(2*k+1) := by
    rw [point_pol, correction]
    simp only [map_mul, map_add, map_pow, map_one, atPoint_X, hC, Int.cast_neg, hpar.neg_pow]
    ring
  have h := congrArg (pointMatrix z) (laurent_varying_interpreted previous b k
    (incomingCost previous b k) rfl)
  rw [point_smul, hscalar, map_mul (pointMatrix z), map_mul (pointMatrix z)] at h
  have h' := congrArg (fun q : QMatrix => q * pointGauge (magnitudeSign previous)) h
  rw [Matrix.smul_mul, mul_assoc (pointMatrix z (reverse (run b k))),
    mul_assoc (pointMatrix z (boundaryFrame b)),
    point_gauge_interpreted z hz _ _ (sign_square b), Matrix.mul_smul,
    ← mul_assoc (pointMatrix z (boundaryFrame b)), ← smul_smul] at h'
  have hne : (magnitudeSign b : ℚ)*(1+(z : ℚ)) ≠ 0 := by
    apply mul_ne_zero _ (one_add_ne_zero hz)
    have hs : (magnitudeSign b : ℚ)*(magnitudeSign b : ℚ) = 1 := by
      rw [← Int.cast_mul, sign_square, Int.cast_one]
    intro hzero
    simp [hzero] at hs
  exact smul_right_injective QMatrix hne h'

/-- A list of intervals in written matrix order, with a condition on
each boundary in action order. -/
inductive RationalProfile (step : ℕ → ℕ → ℕ → Prop) : ℕ → List (ℕ × ℕ) → ℕ → Prop where
  | nil (b : ℕ) : RationalProfile step b [] b
  | cons {start previous b k : ℕ} {rest : List (ℕ × ℕ)}
      (tail : RationalProfile step start rest previous) (h : step previous b k) :
      RationalProfile step start ((b,k)::rest) b

def PointCertificate (z : ℚˣ) (start finish : ℕ) (raw : M) (order : ℕ) (q : QMatrix) :
    Prop :=
  ((-(z : ℚ))^order) • (pointMatrix z (reverse raw) * pointFrame z start) = pointFrame z finish * q

theorem PointCertificate.mul {z : ℚˣ} {start middle finish : ℕ} {a b : M} {d e : ℕ}
    {p q : QMatrix} (outer : PointCertificate z middle finish b e q)
    (inner : PointCertificate z start middle a d p) :
    PointCertificate z start finish (b*a) (e+d) (q*p) := by
  unfold PointCertificate at *
  rw [pow_add, ← smul_smul, map_mul, map_mul, mul_assoc, ← Matrix.mul_smul, inner,
    ← mul_assoc (pointMatrix z (reverse b)), ← Matrix.smul_mul, outer, mul_assoc]

theorem PointCertificate.interval (z : ℚˣ) (hz : |(z : ℚ)|=(1/10 : ℚ))
    (previous b k : ℕ) : PointCertificate z previous b (run b k) (2*k+1)
      (pointTransfer z (pointCoupling z previous b k) k) :=
  point_step z hz previous b k

/-- A closed certificate for the identity matrix has a scalar transfer. -/
theorem PointCertificate.eq_smul_of_eq_one {z : ℚˣ} (hz : |(z : ℚ)|=(1/10 : ℚ))
    {b : ℕ} {raw : M} {d : ℕ} {q : QMatrix}
    (hq : PointCertificate z b b raw d q) (hid : raw=1) :
    q = ((-(z : ℚ))^d) • (1 : QMatrix) := by
  have heq : pointFrame z b * q = pointFrame z b * (((-(z : ℚ))^d) • (1 : QMatrix)) := by
    unfold PointCertificate at hq
    simpa only [hid, map_one, one_mul, Matrix.mul_smul, mul_one] using hq.symm
  have heq' := congrArg (fun A : QMatrix => (pointFrame z b).adjugate*A) heq
  simp only [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul] at heq'
  have hqFinal := smul_right_injective QMatrix (pointFrame_det z hz b) heq'
  exact hqFinal

theorem PointCertificate.ne_one_of_coordinate {z : ℚˣ} (hz : |(z : ℚ)|=(1/10 : ℚ))
    {b : ℕ} {raw : M} {d : ℕ} {q : QMatrix}
    (hq : PointCertificate z b b raw d q)
    (hstrict : (1/10 : ℚ)^d < |(q *ᵥ (![1,0,0] : Vector)) 0|) : raw≠1 := by
  intro hid
  rw [hq.eq_smul_of_eq_one hz hid] at hstrict
  have habs : |(-(z : ℚ))^d| = (1/10 : ℚ)^d := by rw [abs_pow, abs_neg, hz]
  have hlt : (1/10 : ℚ)^d < |(-(z : ℚ))^d| := by
    simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, mul_one] using hstrict
  rw [habs] at hlt
  exact (lt_irrefl _ hlt)

private theorem profile_at_point (z : ℚˣ) (hz : |(z : ℚ)|=radius)
    {step : ℕ → ℕ → ℕ → Prop}
    (hstep : ∀ prev b k, step prev b k → -radius≤pointCoupling z prev b k)
    {start finish : ℕ} {intervals : List (ℕ × ℕ)}
    (h : RationalProfile step start intervals finish) :
    ∃ q : QMatrix,
      PointCertificate z start finish ((intervals.map (fun p => run p.1 p.2)).prod)
        (intervals.map intervalOrder).sum q ∧
      ∀ v, inCone v →
        let out := q *ᵥ v
        let weight := radius^(intervals.map intervalOrder).sum*v 0
        inCone out ∧ weight≤out 0 ∧ (intervals≠[] → weight<out 0) := by
  induction h with
  | nil =>
    refine ⟨1,by simp [PointCertificate], ?_⟩
    intro v hv
    simpa using hv
  | @cons previous b k rest htail hc ih =>
    obtain ⟨q,hq,hv⟩ := ih
    refine ⟨pointTransfer z (pointCoupling z previous b k) k*q, ?_, ?_⟩
    · have hs : PointCertificate z previous b (run b k) (intervalOrder (b,k))
          (pointTransfer z (pointCoupling z previous b k) k) := point_step z hz previous b k
      exact hs.mul hq
    · intro v hv₀
      rw [← Matrix.mulVec_mulVec]
      obtain ⟨hcone,hbound,_⟩ := hv v hv₀
      obtain ⟨hcone',hgain⟩ := transfer_preserves hz _ _ (hstep previous b k hc) (q *ᵥ v) hcone
      have hpre : 0 ≤ radius^(2*k+1) := pow_nonneg radius_pos.le _
      have hmul := (mul_le_mul_of_nonneg_left hbound hpre).trans_lt hgain
      have hlt : radius^((((b,k)::rest).map intervalOrder).sum)*v 0 <
          (pointTransfer z (pointCoupling z previous b k) k *ᵥ (q *ᵥ v)) 0 := by
        simpa only [List.map_cons, List.sum_cons, intervalOrder, pow_add, mul_assoc] using hmul
      exact ⟨hcone',hlt.le,fun _ => hlt⟩

/-- A closed profile with coupling at least `-1/10` is detected at either
rational point of absolute value `1/10` in the inverse parameter. -/
theorem rationalPoint_raw_ne_one (z : ℚˣ) (hz : |(z : ℚ)|=(1/10 : ℚ))
    {step : ℕ → ℕ → ℕ → Prop}
    (hstep : ∀ previous b k, step previous b k → -(1/10 : ℚ)≤pointCoupling z previous b k)
    (b : ℕ) (intervals : List (ℕ × ℕ))
    (hne : intervals≠[]) (h : RationalProfile step b intervals b) :
    ((intervals.map (fun p => run p.1 p.2)).prod)≠1 := by
  obtain ⟨q,hq,hcone⟩ := profile_at_point z hz hstep h
  have hseed : inCone (![1,0,0] : Vector) := by norm_num [inCone]
  have hstrict := (hcone _ hseed).2.2 hne
  apply hq.ne_one_of_coordinate hz
  rw [Matrix.cons_val_zero, mul_one] at hstrict
  exact hstrict.trans_le (le_abs_self _)

theorem rationalPoint_fold_ne_one_of_rotation (z : ℚˣ) (hz : |(z : ℚ)|=(1/10 : ℚ))
    {step : ℕ → ℕ → ℕ → Prop}
    (hstep : ∀ previous b k, step previous b k → -(1/10 : ℚ)≤pointCoupling z previous b k)
    (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator≠b.generator))
    (b : ℕ) (intervals : List (ℕ × ℕ)) (hne : intervals≠[])
    (h : RationalProfile step b intervals b)
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals)) :
    rho (foldFree (signedSyllableWord (x::xs)))≠1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [varyingTurns_matrix]
  exact rationalPoint_raw_ne_one z hz hstep b intervals hne h

/-- At the negative point, a block with costs `1, -2, -2` and opposite
large couplings can send an input from the symmetric cone to a vector
with zero first coordinate. -/
theorem oppositeEqualBlock_zero_first :
    ∃ w : Vector, 0 < |w 0| ∧ |w 1| ≤ 2*|w 0| ∧ |w 2| ≤ 2*|w 0| ∧
      let a := pointTransfer (-radius) (pointCoupling (-radius) 0 0 0) 0 *ᵥ w
      let b := pointTransfer (-radius) (pointCoupling (-radius) 0 3 0) 0 *ᵥ a
      let c := pointTransfer (-radius) (pointCoupling (-radius) 3 9 1) 1 *ᵥ b
      c 0 = 0 := by
  refine ⟨![1,2587152369/11220877900,0],?_⟩
  simp only [transfer_mulVec]
  norm_num [pointCoupling,magnitudeSign,incomingCost,
    etaAt,xiAt,normalized,atPoint,vLoss,vGain,eta,xi,row]

end

end Burau4.ExteriorOddEndpoint
