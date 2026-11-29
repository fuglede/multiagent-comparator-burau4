import Proofs.ExteriorOddIsolatedNegative

/-! A positive incoming cost, a negative cost, and a sign-compatible
third coupling give a block that can reenter the symmetric cone. -/

namespace Burau4.ExteriorOddEndpoint

open CubePingPong
open scoped Matrix

noncomputable section

private abbrev radius : ℚ := 1 / 10
private abbrev Vector := Fin 3 → ℚ

private theorem scale_pos (k : ℕ) : 0 < radius^(2*k+1) := pow_pos (by norm_num) _

private theorem scale_le_radius (k : ℕ) : radius^(2*k+1) ≤ radius := by
  rw [pow_succ']
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

private theorem neg_symmetricCone (w : Vector) :
    symmetricCone (-w) ↔ symmetricCone w := by
  simp [symmetricCone]

private theorem aligned_positive_step {z : ℚ} (hz : |z| = radius) (r : ℚ) (k : ℕ)
    (w : Vector) (hw : symmetricCone w) (hu : 0 < w 0) (hr : 0 ≤ r*w 1) :
    let out := pointTransfer z r k *ᵥ w
    symmetricCone out ∧ radius^(2*k+1)*|w 0| < |out 0| := by
  let out := pointTransfer z r k *ᵥ w
  have hv : |w 2| ≤ 2*w 0 := by simpa only [abs_of_pos hu] using hw.2.2
  obtain ⟨hU,_,_,hY,hV⟩ := signed_centered_transfer_bounds hz r k w hu.le hv
  change _ ≤ out 0-r*w 1 at hU
  change |out 1| ≤ _ at hY
  change out 2 = r*w 1 at hV
  have hu' : 0 < out 0 := by linarith only [hu,hr,hU]
  have hs := mul_le_mul_of_nonneg_right (scale_le_radius k) hu.le
  norm_num at hs
  change symmetricCone out ∧ _
  rw [symmetricCone, abs_of_pos hu, abs_of_pos hu', hV, abs_of_nonneg hr]
  exact ⟨⟨hu',by linarith only [hu,hU,hr,hY],by linarith only [hu,hU,hr]⟩,
    by linarith only [hu,hU,hr,hs]⟩

/-- When the incoming coupling reinforces the first coordinate, the
transfer preserves the symmetric cone and gives strict growth. -/
theorem aligned_coupling_step {z : ℚ} (hz : |z| = radius) (r : ℚ) (k : ℕ)
    (w : Vector) (hw : symmetricCone w) (hr : 0 ≤ (r*w 1)*w 0) :
    let out := pointTransfer z r k *ᵥ w
    symmetricCone out ∧ radius^(2*k+1)*|w 0| < |out 0| := by
  rcases le_total 0 (w 0) with h | h
  · have hu : 0 < w 0 := by simpa only [abs_of_nonneg h] using hw.1
    exact aligned_positive_step hz r k w hw hu (nonneg_of_mul_nonneg_left hr hu)
  · have hu : 0 < (-w) 0 := by simpa only [Pi.neg_apply,abs_of_nonpos h] using hw.1
    have hprod : 0 ≤ (r*(-w) 1)*(-w) 0 := by
      simpa only [Pi.neg_apply,mul_neg,neg_mul,neg_neg] using hr
    have hout := aligned_positive_step hz r k (-w) ((neg_symmetricCone w).2 hw) hu
      (nonneg_of_mul_nonneg_left hprod hu)
    simpa only [Matrix.mulVec_neg,neg_symmetricCone,Pi.neg_apply,abs_neg] using hout

private theorem aligned_triple_growth {z : ℚ} (hz : |z| = radius)
    (r₀ r₁ r₂ : ℚ) (k₀ k₁ k₂ : ℕ) (hsmall : |r₀| ≤ radius) (hlarge : 10 ≤ |r₁|)
    (hsign : 0 ≤ r₁*r₂) (w : Vector) (hw : symmetricCone w) (hu : 0 < w 0) :
    let a := pointTransfer z r₀ k₀ *ᵥ w
    let b := pointTransfer z r₁ k₁ *ᵥ a
    let c := pointTransfer z r₂ k₂ *ᵥ b
    symmetricCone c ∧ radius^((2*k₂+1)+((2*k₁+1)+(2*k₀+1)))*|w 0| < |c 0| := by
  let a := pointTransfer z r₀ k₀ *ᵥ w
  let b := pointTransfer z r₁ k₁ *ᵥ a
  let c := pointTransfer z r₂ k₂ *ᵥ b
  change symmetricCone c ∧ _ < |c 0|
  obtain ⟨ha,hratio,hga⟩ := small_coupling_step hz r₀ k₀ hsmall w hw
  obtain ⟨hb,hgb⟩ := large_coupling_step hz r₁ k₁ hlarge a ha hratio
  have hv : |w 2| ≤ 2*w 0 := by simpa only [abs_of_pos hu] using hw.2.2
  obtain ⟨haUlow,_,haYlow,_,_⟩ := signed_centered_transfer_bounds hz r₀ k₀ w hu.le hv
  change _ ≤ a 0-r₀*w 1 at haUlow
  change _ ≤ a 1 at haYlow
  have hry : -(1/5 : ℚ)*w 0 ≤ r₀*w 1 := by
    have hy : |w 1| ≤ 2*w 0 := by simpa only [abs_of_pos hu] using hw.2.1
    have h : |r₀*w 1| ≤ (1/5 : ℚ)*w 0 := by
      rw [abs_mul]
      calc _ ≤ radius*(2*w 0) := mul_le_mul hsmall hy (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    simpa only [neg_mul] using (abs_le.mp h).1
  have haU : 0 < a 0 := by linarith only [haUlow,hry,hu]
  have haY : 0 < a 1 := by linarith only [haYlow,hu]
  have haV' : |a 2| ≤ 2*|a 0| := ha.2.2
  change |a 0| / 2 ≤ |a 1| at hratio
  have haV : |a 2| ≤ 2*a 0 := by simpa only [abs_of_pos haU] using haV'
  have haR : a 0 / 2 ≤ a 1 := by simpa only [abs_of_pos haU,abs_of_pos haY] using hratio
  obtain ⟨hbUl,hbUh,hbYlow,_,_⟩ := signed_centered_transfer_bounds hz r₁ k₁ a haU.le haV
  change _ ≤ b 0-r₁*a 1 at hbUl
  change b 0-r₁*a 1 ≤ _ at hbUh
  change _ ≤ b 1 at hbYlow
  have hbY : 0 < b 1 := by linarith only [hbYlow,haU]
  have hlarge' : (5 : ℚ)*a 0 ≤ |r₁| * a 1 := by
    calc _ = 10*(a 0 / 2) := by ring
      _ ≤ _ := mul_le_mul hlarge haR (div_nonneg haU.le (by norm_num)) (abs_nonneg _)
  have hbSign : 0 ≤ r₂*b 0 := by
    rcases mul_nonneg_iff.mp hsign with ⟨hr₁,hr₂⟩ | ⟨hr₁,hr₂⟩
    · rw [abs_of_nonneg hr₁] at hlarge'
      have hbU : 0 ≤ b 0 := by linarith only [hbUl,haU,hlarge']
      exact mul_nonneg hr₂ hbU
    · rw [abs_of_nonpos hr₁,neg_mul] at hlarge'
      have hbU : b 0 ≤ 0 := by linarith only [hbUh,haU,hlarge']
      exact mul_nonneg_of_nonpos_of_nonpos hr₂ hbU
  have hbAlign : 0 ≤ (r₂*b 1)*b 0 := by
    rw [mul_comm r₂ (b 1),mul_assoc]
    exact mul_nonneg hbY.le hbSign
  obtain ⟨hc,hgc⟩ := aligned_coupling_step hz r₂ k₂ b hb hbAlign
  rw [pow_add radius (2*k₂+1),pow_add radius (2*k₁+1),mul_assoc,mul_assoc]
  have hab := (mul_le_mul_of_nonneg_left hga.le (scale_pos k₁).le).trans hgb.le
  exact ⟨hc,(mul_le_mul_of_nonneg_left hab (scale_pos k₂).le).trans_lt hgc⟩

/-- The first cost is positive, the second is negative, and the last two
couplings have the same sign. The third cost can have any magnitude. -/
theorem alignedTriple_at_point (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    {start first second finish k₀ k₁ k₂ : ℕ}
    (hsmall : 1 ≤ incomingCost start first k₀)
    (hlarge : incomingCost first second k₁ ≤ -1)
    (hsign : 0 ≤ pointCoupling z first second k₁ * pointCoupling z second finish k₂) :
    ConeCertificate z start finish [(finish,k₂),(second,k₁),(first,k₀)] := by
  let r₀ := pointCoupling z start first k₀
  let r₁ := pointCoupling z first second k₁
  let r₂ := pointCoupling z second finish k₂
  let p₀ := pointTransfer z r₀ k₀
  let p₁ := pointTransfer z r₁ k₁
  let p₂ := pointTransfer z r₂ k₂
  apply ConeCertificate.of_growth (q := p₂*(p₁*p₀))
  · simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,List.sum_cons,
      List.sum_nil,Nat.add_zero,intervalOrder] using
      (PointCertificate.interval z hz second finish k₂).mul
        ((PointCertificate.interval z hz first second k₁).mul
          (PointCertificate.interval z hz start first k₀))
  · intro w hw
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,intervalOrder]
    have hy := aligned_triple_growth hz r₀ r₁ r₂ k₀ k₁ k₂
      (coupling_small hz hsmall) (coupling_large hz hlarge) hsign
    rcases le_total 0 (w 0) with h | h
    · exact hy w hw (by simpa only [abs_of_nonneg h] using hw.1)
    · have hold := hy (-w) ((neg_symmetricCone w).2 hw)
        (by simpa only [Pi.neg_apply,abs_of_nonpos h] using hw.1)
      simpa only [Matrix.mulVec_neg,neg_symmetricCone,Pi.neg_apply,abs_neg] using hold

end

end Burau4.ExteriorOddEndpoint
