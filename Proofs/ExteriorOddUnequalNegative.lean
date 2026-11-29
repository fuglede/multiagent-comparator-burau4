import Proofs.ExteriorOddIsolatedNegative

/-! Two consecutive negative costs with unequal exponents, preceded
by a positive cost. The larger coupling dominates at either point. -/

namespace Burau4.ExteriorOddEndpoint

open CubePingPong
open scoped Matrix

noncomputable section

private abbrev radius : ℚ := 1 / 10
private abbrev QMatrix := Matrix (Fin 3) (Fin 3) ℚ
private abbrev Vector := Fin 3 → ℚ

private theorem unequal_large_couplings {z r₁ r₂ : ℚ} (hz : |z| = radius)
    (k₁ k₂ : ℕ) (hr₁ : 10 ≤ |r₁|) (hr₂ : 10 ≤ |r₂|)
    (hdom : 10 * |r₂| ≤ |r₁| ∨ 10 * |r₁| ≤ |r₂|)
    (w : Vector) (hw : symmetricCone w) (hy : |w 0| / 2 ≤ |w 1|) :
    let a := pointTransfer z r₁ k₁ *ᵥ w
    let b := pointTransfer z r₂ k₂ *ᵥ a
    symmetricCone b ∧ |w 0| ≤ |b 0| ∧ (10 * |r₂| ≤ |r₁| → |b 0| / 2 ≤ |b 1|) := by
  let a := pointTransfer z r₁ k₁ *ᵥ w
  let b := pointTransfer z r₂ k₂ *ᵥ a
  let p := |r₁*w 1|
  let q := |r₂*a 1|
  let u := |w 0|
  change symmetricCone b ∧ u ≤ |b 0| ∧ (10 * |r₂| ≤ |r₁| → |b 0| / 2 ≤ |b 1|)
  obtain ⟨haCone,_⟩ := large_coupling_step hz r₁ k₁ hr₁ w hw hy
  obtain ⟨_,haCenter,haY₀,haY₁,_⟩ := centered_transfer_bounds hz r₁ k₁ w hw.2.2
  obtain ⟨hbCenter₀,hbCenter₁,hbYmin,hbY,hbV⟩ := centered_transfer_bounds hz r₂ k₂ a haCone.2.2
  have hu : 0 < u := hw.1
  have hp₀ : |r₁| * (u / 2) ≤ p := by
    dsimp only [p]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg r₁)
  have hp₁ : p ≤ 2*(|r₁| * u) := by
    dsimp only [p]
    rw [abs_mul, show 2*(|r₁| * u) = |r₁| * (2*u) by ring]
    exact mul_le_mul_of_nonneg_left hw.2.1 (abs_nonneg r₁)
  have hq₀ : |r₂| * ((873 / 1000 : ℚ)*u) ≤ q := by
    dsimp only [q]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left haY₀ (abs_nonneg r₂)
  have hq₁ : q ≤ |r₂| * ((1127 / 1000 : ℚ)*u) := by
    dsimp only [q]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left haY₁ (abs_nonneg r₂)
  have haLower : p-(229 / 200 : ℚ)*u ≤ |a 0| := by
    have hh := abs_sub_abs_le_abs_add (r₁*w 1) (a 0-r₁*w 1)
    rw [add_comm (r₁*w 1), sub_add_cancel] at hh
    change p - |a 0-r₁*w 1| ≤ |a 0| at hh
    linarith only [haCenter,hh]
  have haUpper : |a 0| ≤ p+(229 / 200 : ℚ)*u := by
    have hh := abs_add_le (a 0-r₁*w 1) (r₁*w 1)
    rw [sub_add_cancel] at hh
    change |a 0| ≤ |a 0-r₁*w 1|+p at hh
    linarith only [haCenter,hh]
  have hbLower₁ : |b 0-r₂*a 1|-q ≤ |b 0| := by
    have hh := abs_sub_abs_le_abs_add (b 0-r₂*a 1) (r₂*a 1)
    rwa [sub_add_cancel] at hh
  have hbLower₂ : q-|b 0-r₂*a 1| ≤ |b 0| := by
    have hh := abs_sub_abs_le_abs_add (r₂*a 1) (b 0-r₂*a 1)
    rwa [add_comm (r₂*a 1), sub_add_cancel] at hh
  have hbV' : |b 2| = q := congrArg abs hbV
  rcases hdom with hlarge | hlarge
  · have hr₁' : (100 : ℚ) ≤ |r₁| := by linarith only [hr₂,hlarge]
    have hp50 : 50*u ≤ p := by
      have hh := mul_le_mul_of_nonneg_right hr₁' (div_nonneg hu.le (by norm_num : (0 : ℚ) ≤ 2))
      linarith only [hh,hp₀]
    have hqSmall : q ≤ (23 / 100 : ℚ)*p := by
      calc
        _ ≤ |r₂| * ((1127 / 1000 : ℚ)*u) := hq₁
        _ ≤ (|r₁| / 10)*((1127 / 1000 : ℚ)*u) :=
          mul_le_mul_of_nonneg_right (by linarith only [hlarge]) (mul_nonneg (by norm_num) hu.le)
        _ = (1127 / 5000 : ℚ)*(|r₁| * (u / 2)) := by ring
        _ ≤ (1127 / 5000 : ℚ)*p := mul_le_mul_of_nonneg_left hp₀ (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have haMin : (39 / 40 : ℚ)*p ≤ |a 0| := by linarith only [haLower,hp50,hu]
    have haMax : |a 0| ≤ (41 / 40 : ℚ)*p := by linarith only [haUpper,hp50,hu]
    have hbMin : (3 / 5 : ℚ)*p ≤ |b 0| := by
      linarith only [hbLower₁,hbCenter₀,haMin,hqSmall,hp50,hu]
    have hbUpper : |b 0| ≤ |b 0-r₂*a 1|+q := by
      have hh := abs_add_le (b 0-r₂*a 1) (r₂*a 1)
      rwa [sub_add_cancel] at hh
    have hbMax : |b 0| ≤ (141 / 100 : ℚ)*p := by
      linarith only [hbUpper,hbCenter₁,haMax,hqSmall,hp50,hu]
    exact ⟨⟨by linarith only [hbMin,hp50,hu],
      by linarith only [hbMin,hbY,haMax,hp50,hu],
      by linarith only [hbMin,hbV',hqSmall,hp50,hu]⟩, by linarith only [hp50,hbMin,hu],
      fun _ => by linarith only [hbMax,hbYmin,haMin,hp50,hu]⟩
  · have hscale : 10*(|r₁| * u) ≤ |r₂| * u := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hlarge hu.le
    have ha10 : 10*u ≤ |r₁| * u := mul_le_mul_of_nonneg_right hr₁ hu.le
    have hb10 : 10*u ≤ |r₂| * u := mul_le_mul_of_nonneg_right hr₂ hu.le
    have hqLo : (873 / 1000 : ℚ)*(|r₂| * u) ≤ q := by
      calc
        _ = |r₂| * ((873 / 1000 : ℚ)*u) := by ring
        _ ≤ _ := hq₀
    have haMax : |a 0| ≤ (17 / 8 : ℚ)*(|r₁| * u) := by
      linarith only [haUpper,hp₁,ha10,hu]
    have haSmall : 4 * |a 0| ≤ q := by linarith only [haMax,hscale,hqLo,ha10,hu]
    have hbMin : (7 / 10 : ℚ)*q ≤ |b 0| := by
      linarith only [hbLower₂,hbCenter₁,haSmall,hqLo,hb10,hu]
    exact ⟨⟨by linarith only [hbMin,hqLo,hb10,hu],
      by linarith only [hbMin,hbY,haSmall,hqLo,hb10,hu],
      by linarith only [hbMin,hbV',hqLo,hb10,hu]⟩, by linarith only [hbMin,hqLo,hb10,hu],
      fun h => by linarith only [h,hlarge,hr₁]⟩

private theorem coupling_dominates {z : ℚ} (hz : |z| = radius)
    {a b c d i j : ℕ} (h : incomingCost a b i < incomingCost c d j) :
    10 * |pointCoupling z c d j| ≤ |pointCoupling z a b i| := by
  rw [coupling_abs hz, coupling_abs hz]
  have hle : incomingCost a b i ≤ incomingCost c d j-1 := by omega
  have hp := zpow_le_zpow_right_of_le_one₀ (by norm_num : 0 < radius)
    (by norm_num : radius ≤ 1) hle
  rw [zpow_sub₀ (by norm_num : radius ≠ 0), zpow_one] at hp
  convert hp using 1
  ring

private theorem negative_pair_step (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    (previous middle b j k : ℕ)
    (h₁ : incomingCost previous middle j ≤ -1) (h₂ : incomingCost middle b k ≤ -1)
    (hne : incomingCost previous middle j ≠ incomingCost middle b k)
    (w : Vector) (hw : symmetricCone w) (hy : |w 0| / 2 ≤ |w 1|) :
    let q₁ := pointTransfer z (pointCoupling z previous middle j) j
    let q₂ := pointTransfer z (pointCoupling z middle b k) k
    let out := (q₂*q₁) *ᵥ w
    symmetricCone out ∧ |w 0| ≤ |out 0| ∧
      (incomingCost previous middle j < incomingCost middle b k → |out 0| / 2 ≤ |out 1|) := by
  let r₁ := pointCoupling z previous middle j
  let r₂ := pointCoupling z middle b k
  have hdom : 10 * |r₂| ≤ |r₁| ∨ 10 * |r₁| ≤ |r₂| := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (coupling_dominates hz h)
    · exact Or.inr (coupling_dominates hz h)
  dsimp only
  rw [← Matrix.mulVec_mulVec]
  obtain ⟨hc,hg,hr⟩ := unequal_large_couplings hz j k (coupling_large hz h₁)
    (coupling_large hz h₂) hdom w hw hy
  exact ⟨hc,hg,fun h => hr (coupling_dominates hz h)⟩

/-- A run of negative costs after a positive-cost step. A dominating
first coupling retains the second-coordinate lower bound, recorded by the
flag, and permits another negative interval. -/
inductive NegativePairRun : ℕ → List (ℕ × ℕ) → ℕ → Bool → Prop where
  | nil (b : ℕ) : NegativePairRun b [] b true
  | pair {start previous middle b j k : ℕ} {rest : List (ℕ × ℕ)} {ready : Bool}
      (tail : NegativePairRun start rest previous true)
      (h₁ : incomingCost previous middle j ≤ -1) (h₂ : incomingCost middle b k ≤ -1)
      (hne : incomingCost previous middle j ≠ incomingCost middle b k)
      (hready : ready = true → incomingCost previous middle j < incomingCost middle b k) :
      NegativePairRun start ((b,k)::(middle,j)::rest) b ready
  | last {start previous b k : ℕ} {rest : List (ℕ × ℕ)}
      (tail : NegativePairRun start rest previous true) (h : incomingCost previous b k ≤ -1) :
      NegativePairRun start ((b,k)::rest) b false

private theorem prepend_bound {u v w : ℚ} {d e : ℕ}
    (h₁ : radius^d*u ≤ v) (h₂ : radius^e*v ≤ w) :
    radius^(e+d)*u ≤ w := by
  rw [pow_add, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (by norm_num) _)).trans h₂

private theorem negative_run_at_point (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    {start finish : ℕ} {intervals : List (ℕ × ℕ)} {ready : Bool}
    (h : NegativePairRun start intervals finish ready) :
    ∃ q : QMatrix,
      PointCertificate z start finish ((intervals.map (fun p => run p.1 p.2)).prod)
        (intervals.map intervalOrder).sum q ∧
      ∀ w, symmetricCone w → |w 0| / 2 ≤ |w 1| →
        let out := q *ᵥ w
        symmetricCone out ∧ radius^(intervals.map intervalOrder).sum * |w 0| ≤ |out 0| ∧
        (ready = true → |out 0| / 2 ≤ |out 1|) := by
  induction h with
  | nil =>
    refine ⟨1,by simp [PointCertificate],?_⟩
    intro w hc hr
    simpa using And.intro hc hr
  | @pair previous middle b j k rest ready hp h₁ h₂ hne hr ih =>
    obtain ⟨q,hq,hv⟩ := ih
    let q₁ := pointTransfer z (pointCoupling z previous middle j) j
    let q₂ := pointTransfer z (pointCoupling z middle b k) k
    refine ⟨(q₂*q₁)*q, ?_, ?_⟩
    · have hc₁ := PointCertificate.interval z hz previous middle j
      have hc₂ := PointCertificate.interval z hz middle b k
      have ha : PointCertificate z start b ((run b k*run middle j)*
          ((rest.map (fun p => run p.1 p.2)).prod))
          (((2*k+1)+(2*j+1))+(rest.map intervalOrder).sum) ((q₂*q₁)*q) :=
        (hc₂.mul hc₁).mul hq
      simpa only [List.map_cons, List.prod_cons, List.sum_cons, intervalOrder, Nat.add_assoc,
        mul_assoc] using ha
    · intro w hw hy
      obtain ⟨hc,hgain,hready⟩ := hv w hw hy
      obtain ⟨hout,hgrow,hrestore⟩ := negative_pair_step z hz previous middle b j k h₁ h₂ hne
        (q *ᵥ w) hc (hready rfl)
      have hs : radius^((2*k+1)+(2*j+1)) * |(q *ᵥ w) 0| ≤ |((q₂*q₁) *ᵥ (q *ᵥ w)) 0| := by
        apply le_trans _ hgrow
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
      have hbound := prepend_bound hgain hs
      simp only [← Matrix.mulVec_mulVec] at hout hrestore hbound
      simp only [← Matrix.mulVec_mulVec, List.map_cons, List.sum_cons, intervalOrder]
      exact ⟨hout, by simpa only [Nat.add_assoc] using hbound, fun htrue => hrestore (hr htrue)⟩
  | @last previous b k rest ht hs ih =>
    obtain ⟨q,hq,hv⟩ := ih
    let p := pointTransfer z (pointCoupling z previous b k) k
    refine ⟨p*q,(PointCertificate.interval z hz previous b k).mul hq,?_⟩
    intro w hw hy
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨hc,hgain,hr⟩ := hv w hw hy
    obtain ⟨hout,hgrow⟩ := large_coupling_step hz _ k (coupling_large hz hs) (q *ᵥ w) hc (hr rfl)
    exact ⟨hout,prepend_bound hgain hgrow.le,by simp⟩

/-- A positive interval supplies the initial lower bound for a run of
negative pairs. Arbitrary blocks with consistent boundaries compose. -/
inductive UnequalNegativeProfile : ℕ → List (ℕ × ℕ) → ℕ → Prop where
  | isolated {start finish : ℕ} {intervals : List (ℕ × ℕ)}
      (h : IsolatedNegativeProfile start intervals finish) :
      UnequalNegativeProfile start intervals finish
  | block {start first finish i : ℕ} {rest : List (ℕ × ℕ)} {ready : Bool}
      (hfirst : 1 ≤ incomingCost start first i) (hrun : NegativePairRun first rest finish ready) :
      UnequalNegativeProfile start (rest++[(first,i)]) finish
  | append {start middle finish : ℕ} {outer inner : List (ℕ × ℕ)}
      (houter : UnequalNegativeProfile middle outer finish)
      (hinner : UnequalNegativeProfile start inner middle) :
      UnequalNegativeProfile start (outer++inner) finish

theorem unequal_profile_at_point (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    {start finish : ℕ} {intervals : List (ℕ × ℕ)}
    (h : UnequalNegativeProfile start intervals finish) :
    ConeCertificate z start finish intervals := by
  induction h with
  | isolated h => exact isolated_profile_at_point z hz h
  | @block start first finish i rest ready hs hrun =>
    obtain ⟨q,hq,hv⟩ := negative_run_at_point z hz hrun
    let p := pointTransfer z (pointCoupling z start first i) i
    refine ConeCertificate.of_growth (q := q*p) ?_ ?_
    · simp only [List.map_append, List.prod_append, List.sum_append]
      change PointCertificate z start finish
        (((rest.map (fun p => run p.1 p.2)).prod)*(run first i*1))
        ((rest.map intervalOrder).sum+((2*i+1)+0)) (q*p)
      rw [mul_one,Nat.add_zero]
      exact hq.mul (PointCertificate.interval z hz start first i)
    · intro w hw
      obtain ⟨hc,hy,hgrow⟩ := small_coupling_step hz _ i (coupling_small hz hs) w hw
      obtain ⟨hout,hgain,_⟩ := hv (p *ᵥ w) hc hy
      have hpos : 0 < radius^(rest.map intervalOrder).sum := pow_pos (by norm_num) _
      have hlt := (mul_lt_mul_of_pos_left hgrow hpos).trans_le hgain
      simp only [← Matrix.mulVec_mulVec, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, intervalOrder]
      rw [pow_add, mul_assoc]
      exact ⟨hout,hlt⟩
  | append _ _ ihouter ihinner => exact ihouter.append ihinner

theorem unequalNegative_raw_ne_one (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    (b : ℕ) (intervals : List (ℕ × ℕ)) (hne : intervals ≠ [])
    (h : UnequalNegativeProfile b intervals b) :
    ((intervals.map (fun p => run p.1 p.2)).prod) ≠ 1 :=
  (unequal_profile_at_point z hz h).ne_one hz hne

theorem unequalNegative_fold_ne_one_of_rotation (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator ≠ b.generator))
    (b : ℕ) (intervals : List (ℕ × ℕ)) (hne : intervals ≠ [])
    (h : UnequalNegativeProfile b intervals b)
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals)) :
    rho (foldFree (signedSyllableWord (x::xs))) ≠ 1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [varyingTurns_matrix]
  exact unequalNegative_raw_ne_one z hz b intervals hne h

end

end Burau4.ExteriorOddEndpoint
