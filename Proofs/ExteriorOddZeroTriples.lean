import Proofs.ExteriorOddIsolatedNegative
import Proofs.ExteriorOddNegativePoint

/-! Zero incoming costs between two costs of at least two at `t = -10`. -/

namespace Burau4.ExteriorOddEndpoint

open CubePingPong
open scoped Matrix

noncomputable section

private abbrev radius : ℚ := 1 / 10
private abbrev QMatrix := Matrix (Fin 3) (Fin 3) ℚ
private abbrev Vector := Fin 3 → ℚ

private theorem negativePoint_abs : |(negativePoint : ℚ)| = radius := by
  norm_num [negativePoint]

private theorem reset_coupling {previous b k : ℕ} (h : 2 ≤ incomingCost previous b k) :
    |pointCoupling negativePoint previous b k| ≤ (1 / 100 : ℚ) := by
  rw [coupling_abs negativePoint_abs]
  have hle := zpow_le_zpow_right_of_le_one₀ (by norm_num : 0 < radius)
    (by norm_num : radius ≤ 1) h
  rwa [show radius^(2 : ℤ) = 1 / 100 by norm_num] at hle

private theorem zero_coupling {previous b k : ℕ} (h : incomingCost previous b k = 0) :
    |pointCoupling negativePoint previous b k| = 1 := by
  rw [coupling_abs negativePoint_abs, h, zpow_zero]

private theorem coupling_mul_bound {r y u a b : ℚ} (hr : |r| ≤ a) (hy : |y| ≤ b*u) :
    |r*y| ≤ (a*b)*u := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul hr hy (abs_nonneg _) ((abs_nonneg _).trans hr)

private theorem triple_positive (r₁ r₂ r₃ : ℚ) (k₁ k₂ k₃ : ℕ)
    (hr₁ : |r₁| ≤ 1 / 100) (hr₂ : |r₂| = 1) (hr₃ : |r₃| ≤ 1 / 100)
    (w : Vector) (hu : 0 < w 0) (hy : |w 1| ≤ 2*w 0) (hv : |w 2| ≤ 2*w 0) :
    let a := pointTransfer (-radius) r₁ k₁ *ᵥ w
    let b := pointTransfer (-radius) r₂ k₂ *ᵥ a
    let c := pointTransfer (-radius) r₃ k₃ *ᵥ b
    (27 / 1000 : ℚ)*w 0 ≤ c 0 ∧ |c 1| ≤ 2*c 0 ∧ |c 2| ≤ 2*c 0 := by
  let a := pointTransfer (-radius) r₁ k₁ *ᵥ w
  let b := pointTransfer (-radius) r₂ k₂ *ᵥ a
  let c := pointTransfer (-radius) r₃ k₃ *ᵥ b
  change (27 / 1000 : ℚ)*w 0 ≤ c 0 ∧ |c 1| ≤ 2*c 0 ∧ |c 2| ≤ 2*c 0
  have hR₁ : |r₁*w 1| ≤ (1 / 50 : ℚ)*w 0 := by
    simpa only [show (1 / 100 : ℚ)*2 = 1 / 50 by norm_num] using coupling_mul_bound hr₁ hy
  obtain ⟨hR₁l,hR₁h⟩ := abs_le.mp hR₁
  obtain ⟨ha₀,ha₁,ha₂,ha₃⟩ := negative_transfer_bounds r₁ k₁ w hu.le
  have haL : (529 / 500 : ℚ)*w 0 ≤ a 0 := by linarith only [ha₀,hv,hR₁l]
  have haH : a 0 ≤ (144 / 125 : ℚ)*w 0 := by linarith only [ha₁,hv,hR₁h]
  have haY : |a 1| ≤ (557 / 500 : ℚ)*w 0 := by linarith only [ha₂,hv]
  have haV : |a 2| ≤ (1 / 50 : ℚ)*w 0 := by
    change a 2 = r₁*w 1 at ha₃
    rwa [ha₃]
  have haPos : 0 ≤ a 0 := by linarith only [haL,hu]
  obtain ⟨hb₀,_,hb₂,hb₃⟩ := negative_transfer_bounds r₂ k₂ a haPos
  have hbV : |b 2| = |a 1| := by
    change b 2 = r₂*a 1 at hb₃
    rw [hb₃, abs_mul, hr₂, one_mul]
  have hR₂ : -(557 / 500 : ℚ)*w 0 ≤ r₂*a 1 := by
    have hb₃' : b 2 = r₂*a 1 := hb₃
    rw [← hb₃']
    simpa only [neg_mul] using (neg_le_neg (hbV.trans_le haY)).trans (neg_abs_le (b 2))
  have hbL : (47 / 1000 : ℚ)*w 0 ≤ b 0 := by linarith only [hb₀,haL,haV,hR₂,hu]
  have hbY : |b 1| ≤ (129 / 100 : ℚ)*w 0 := by linarith only [hb₂,haH,haV,hu]
  have hbV' : |b 2| ≤ (28 / 25 : ℚ)*w 0 := by linarith only [hbV,haY,hu]
  have hbPos : 0 ≤ b 0 := by linarith only [hbL,hu]
  obtain ⟨hc₀,_,hc₂,hc₃⟩ := negative_transfer_bounds r₃ k₃ b hbPos
  have hR₃ : |r₃*b 1| ≤ (129 / 10000 : ℚ)*w 0 := by
    simpa only [show (1 / 100 : ℚ)*(129 / 100) = 129 / 10000 by norm_num] using
      coupling_mul_bound hr₃ hbY
  have hR₃l := (neg_le_neg hR₃).trans (neg_abs_le _)
  have hcL : (1098 / 1000 : ℚ)*b 0-(241 / 10000 : ℚ)*w 0 ≤ c 0 := by
    linarith only [hc₀,hbV',hR₃l]
  have hcV : |c 2| ≤ (129 / 10000 : ℚ)*w 0 := by
    change c 2 = r₃*b 1 at hc₃
    rwa [hc₃]
  exact ⟨by linarith only [hcL,hbL,hu], by linarith only [hc₂,hcL,hbV',hbL,hu],
    by linarith only [hcV,hcL,hbL,hu]⟩

private theorem triple_preserves (r₁ r₂ r₃ : ℚ) (k₁ k₂ k₃ : ℕ)
    (hr₁ : |r₁| ≤ 1 / 100) (hr₂ : |r₂| = 1) (hr₃ : |r₃| ≤ 1 / 100)
    (w : Vector) (hw : symmetricCone w) :
    let q := pointTransfer (-radius) r₃ k₃ * pointTransfer (-radius) r₂ k₂ *
      pointTransfer (-radius) r₁ k₁
    symmetricCone (q *ᵥ w) ∧ (27 / 1000 : ℚ)*|w 0| ≤ |(q *ᵥ w) 0| := by
  let q := pointTransfer (-radius) r₃ k₃ * pointTransfer (-radius) r₂ k₂ *
    pointTransfer (-radius) r₁ k₁
  change symmetricCone (q *ᵥ w) ∧ (27 / 1000 : ℚ)*|w 0| ≤ |(q *ᵥ w) 0|
  have hpos (v : Vector) (hv : symmetricCone v) (hu : 0 ≤ v 0) :
      symmetricCone (q *ᵥ v) ∧ (27 / 1000 : ℚ)*|v 0| ≤ |(q *ᵥ v) 0| := by
    obtain ⟨h₀,h₁,h₂⟩ := hv
    rw [abs_of_nonneg hu] at h₀ h₁ h₂ ⊢
    have h : (27 / 1000 : ℚ)*v 0 ≤ (q *ᵥ v) 0 ∧
        |(q *ᵥ v) 1| ≤ 2*(q *ᵥ v) 0 ∧ |(q *ᵥ v) 2| ≤ 2*(q *ᵥ v) 0 := by
      simpa only [q, ← Matrix.mulVec_mulVec] using
        triple_positive r₁ r₂ r₃ k₁ k₂ k₃ hr₁ hr₂ hr₃ v h₀ h₁ h₂
    have hout : 0 < (q *ᵥ v) 0 := by linarith only [h₀,h.1]
    exact ⟨by simpa only [symmetricCone, abs_of_pos hout] using
      (show 0 < (q *ᵥ v) 0 ∧ _ ∧ _ from ⟨hout,h.2⟩),
      by simpa only [abs_of_pos hout] using h.1⟩
  by_cases hu : 0 ≤ w 0
  · exact hpos w hw hu
  · have hneg : symmetricCone (-w) := by simpa [symmetricCone] using hw
    have h := hpos (-w) hneg (by simpa using le_of_not_ge hu)
    simpa [Matrix.mulVec_neg, symmetricCone] using h

/-- Profiles assembled from positive intervals, positive–negative pairs,
and disjoint triples whose middle cost is zero. The two outer costs of
each triple are at least two. Intervals are listed in written order. -/
inductive ZeroTripleProfile : ℕ → List (ℕ × ℕ) → ℕ → Prop where
  | isolated {start finish : ℕ} {intervals : List (ℕ × ℕ)}
      (h : IsolatedNegativeProfile start intervals finish) :
      ZeroTripleProfile start intervals finish
  | triple {start first middle finish i j k : ℕ}
      (hfirst : 2 ≤ incomingCost start first i)
      (hmiddle : incomingCost first middle j = 0)
      (hlast : 2 ≤ incomingCost middle finish k) :
      ZeroTripleProfile start [(finish,k),(middle,j),(first,i)] finish
  | append {start middle finish : ℕ} {outer inner : List (ℕ × ℕ)}
      (houter : ZeroTripleProfile middle outer finish)
      (hinner : ZeroTripleProfile start inner middle) :
      ZeroTripleProfile start (outer++inner) finish

private theorem zero_triple_at_point (start first middle finish i j k : ℕ)
    (h₁ : 2 ≤ incomingCost start first i) (h₂ : incomingCost first middle j = 0)
    (h₃ : 2 ≤ incomingCost middle finish k) :
    ConeCertificate negativePoint start finish [(finish,k),(middle,j),(first,i)] := by
  let r₁ := pointCoupling negativePoint start first i
  let r₂ := pointCoupling negativePoint first middle j
  let r₃ := pointCoupling negativePoint middle finish k
  let q₁ := pointTransfer negativePoint r₁ i
  let q₂ := pointTransfer negativePoint r₂ j
  let q₃ := pointTransfer negativePoint r₃ k
  refine ConeCertificate.of_growth (q := q₃*(q₂*q₁)) ?_ ?_
  · have hc₁ := PointCertificate.interval negativePoint negativePoint_abs start first i
    have hc₂ := PointCertificate.interval negativePoint negativePoint_abs first middle j
    have hc₃ := PointCertificate.interval negativePoint negativePoint_abs middle finish k
    change PointCertificate negativePoint start finish
      (run finish k * (run middle j * (run first i * 1)))
      ((2*k+1) + ((2*j+1) + ((2*i+1) + 0))) (q₃*(q₂*q₁))
    rw [mul_one, Nat.add_zero]
    exact hc₃.mul (hc₂.mul hc₁)
  · intro w hw
    rw [← mul_assoc q₃ q₂ q₁]
    obtain ⟨hcone,hgood⟩ := triple_preserves r₁ r₂ r₃ i j k (reset_coupling h₁)
      (zero_coupling h₂) (reset_coupling h₃) w hw
    let d := ([(finish,k),(middle,j),(first,i)].map intervalOrder).sum
    have hd : 3 ≤ d := by
      simp only [d, List.map_cons, List.sum_cons, List.sum_nil, intervalOrder]
      omega
    have hsmall : radius^d ≤ (1 / 1000 : ℚ) := by
      have hd' : 3+(d-3)=d := by omega
      rw [← hd', pow_add, show radius^(3 : ℕ) = (1 / 1000 : ℚ) by norm_num]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have hscale := mul_le_mul_of_nonneg_right hsmall (abs_nonneg (w 0))
    have hstrict := mul_lt_mul_of_pos_right (by norm_num : (1 / 1000 : ℚ) < 27 / 1000) hw.1
    exact ⟨hcone, hscale.trans_lt (hstrict.trans_le hgood)⟩

theorem zero_profile_at_point {start finish : ℕ} {intervals : List (ℕ × ℕ)}
    (h : ZeroTripleProfile start intervals finish) :
    ConeCertificate negativePoint start finish intervals := by
  induction h with
  | isolated h => exact isolated_profile_at_point negativePoint negativePoint_abs h
  | triple h₁ h₂ h₃ => exact zero_triple_at_point _ _ _ _ _ _ _ h₁ h₂ h₃
  | append _ _ ihouter ihinner => exact ihouter.append ihinner

/-- Detect nonempty closed profiles of isolated negative costs and zero
triples at `t = -10`. -/
theorem zeroTriple_raw_ne_one (b : ℕ) (intervals : List (ℕ × ℕ))
    (hne : intervals ≠ []) (h : ZeroTripleProfile b intervals b) :
    ((intervals.map (fun p => run p.1 p.2)).prod) ≠ 1 :=
  (zero_profile_at_point h).ne_one negativePoint_abs hne

theorem zeroTriple_fold_ne_one_of_rotation (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator ≠ b.generator))
    (b : ℕ) (intervals : List (ℕ × ℕ)) (hne : intervals ≠ [])
    (h : ZeroTripleProfile b intervals b)
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals)) :
    rho (foldFree (signedSyllableWord (x::xs))) ≠ 1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [varyingTurns_matrix]
  exact zeroTriple_raw_ne_one b intervals hne h

end

end Burau4.ExteriorOddEndpoint
