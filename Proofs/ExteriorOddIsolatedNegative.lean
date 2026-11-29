import Proofs.ExteriorOddRationalPoint
import Mathlib.Algebra.Order.Field.Power

/-! A positive incoming cost followed by a negative cost gives a
two-interval expansion, for either rational point of absolute value ten. -/

namespace Burau4.ExteriorOddEndpoint

open CubePingPong
open scoped Matrix

noncomputable section

private abbrev radius : ℚ := 1 / 10
private abbrev QMatrix := Matrix (Fin 3) (Fin 3) ℚ
private abbrev Vector := Fin 3 → ℚ

private theorem radius_pos : 0 < radius := by norm_num
private theorem radius_le_one : radius ≤ 1 := by norm_num

def symmetricCone (w : Vector) : Prop :=
  0 < |w 0| ∧ |w 1| ≤ 2 * |w 0| ∧ |w 2| ≤ 2 * |w 0|

private theorem interval_scale_le_radius (k : ℕ) : radius^(2 * k+1) ≤ radius := by
  rw [pow_succ']
  exact mul_le_of_le_one_right radius_pos.le (pow_le_one₀ radius_pos.le radius_le_one)

theorem small_coupling_step {z : ℚ} (hz : |z|=radius) (r : ℚ) (k : ℕ)
    (hr : |r| ≤ radius) (w : Vector) (hw : symmetricCone w) :
    let out := pointTransfer z r k *ᵥ w
    symmetricCone out ∧ |out 0| / 2 ≤ |out 1| ∧
      radius^(2 * k+1) * |w 0| < |out 0| := by
  let out := pointTransfer z r k *ᵥ w
  change symmetricCone out ∧ |out 0| / 2 ≤ |out 1| ∧ radius^(2 * k+1) * |w 0| < |out 0|
  obtain ⟨hu,hy,hv⟩ := hw
  obtain ⟨hα₀,hα₁,hβ₀,hβ₁,hV⟩ := centered_transfer_bounds hz r k w hv
  have hry : |r * w 1| ≤ (1 / 5 : ℚ) * |w 0| := by
    rw [abs_mul]
    have hm := mul_le_mul hr hy (abs_nonneg _) radius_pos.le
    norm_num at hm
    linarith only [hm]
  have hlo := abs_sub_abs_le_abs_add (out 0-r * w 1) (r * w 1)
  have hhi := abs_add_le (out 0-r * w 1) (r * w 1)
  rw [sub_add_cancel] at hlo hhi
  have hu₀ : (131 / 200 : ℚ) * |w 0| ≤ |out 0| := by linarith only [hlo,hα₀,hry]
  have hu₁ : |out 0| ≤ (269 / 200 : ℚ) * |w 0| := by linarith only [hhi,hα₁,hry]
  have hv' : |out 2| ≤ (1 / 5 : ℚ) * |w 0| := by
    change out 2 = r * w 1 at hV
    rwa [hV]
  have hscale := mul_le_mul_of_nonneg_right (interval_scale_le_radius k) hu.le
  norm_num at hscale
  exact ⟨⟨by linarith only [hu,hu₀], by linarith only [hu,hu₀,hβ₁],
    by linarith only [hu,hu₀,hv']⟩, by linarith only [hu,hu₁,hβ₀],
    by linarith only [hu,hu₀,hscale]⟩

theorem large_coupling_step {z : ℚ} (hz : |z|=radius) (r : ℚ) (k : ℕ)
    (hr : 10 ≤ |r|) (w : Vector) (hw : symmetricCone w) (hy : |w 0| / 2 ≤ |w 1|) :
    let out := pointTransfer z r k *ᵥ w
    symmetricCone out ∧ radius^(2 * k+1) * |w 0| < |out 0| := by
  let out := pointTransfer z r k *ᵥ w
  change symmetricCone out ∧ radius^(2 * k+1) * |w 0| < |out 0|
  obtain ⟨hu,_,hv⟩ := hw
  obtain ⟨_,hα₁,_,hβ₁,hV⟩ := centered_transfer_bounds hz r k w hv
  have hry : (5 : ℚ) * |w 0| ≤ |r * w 1| := by
    rw [abs_mul]
    have hm := mul_le_mul hr hy (div_nonneg (abs_nonneg _) (by norm_num)) (abs_nonneg r)
    linarith only [hm]
  have hlo := abs_sub_abs_le_abs_add (r * w 1) (out 0-r * w 1)
  rw [add_comm (r * w 1), sub_add_cancel] at hlo
  have hu₀ : (771 / 200 : ℚ) * |w 0| ≤ |out 0| := by linarith only [hlo,hα₁,hry]
  have hv' := abs_sub (out 0) (out 0-r * w 1)
  rw [sub_sub_cancel] at hv'
  change out 2 = r * w 1 at hV
  have hbound : |out 2| ≤ |out 0|+|out 0-r * w 1| := by rwa [hV]
  have hscale := mul_le_mul_of_nonneg_right (interval_scale_le_radius k) hu.le
  norm_num at hscale
  exact ⟨⟨by linarith only [hu,hu₀], by linarith only [hu,hu₀,hβ₁],
    by linarith only [hu,hu₀,hα₁,hbound]⟩, by linarith only [hu,hu₀,hscale]⟩

theorem coupling_abs {z : ℚ} (hz : |z|=radius) (previous b k : ℕ) :
    |pointCoupling z previous b k| = radius^(incomingCost previous b k) := by
  rw [pointCoupling, abs_mul, abs_zpow, hz]
  simp only [Int.cast_mul, magnitudeSign, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem coupling_small {z : ℚ} (hz : |z|=radius) {previous b k : ℕ}
    (h : 1 ≤ incomingCost previous b k) : |pointCoupling z previous b k| ≤ radius := by
  rw [coupling_abs hz]
  simpa only [zpow_one] using zpow_le_zpow_right_of_le_one₀ radius_pos radius_le_one h

theorem coupling_large {z : ℚ} (hz : |z|=radius) {previous b k : ℕ}
    (h : incomingCost previous b k ≤ -1) : 10 ≤ |pointCoupling z previous b k| := by
  rw [coupling_abs hz]
  have hh := zpow_le_zpow_right_of_le_one₀ radius_pos radius_le_one h
  rwa [show radius^(-1 : ℤ)=10 by norm_num] at hh

/-- Every negative incoming cost is paired with the preceding positive
incoming cost. Intervals are listed in written matrix order. -/
inductive IsolatedNegativeProfile : ℕ → List (ℕ × ℕ) → ℕ → Prop where
  | nil (b : ℕ) : IsolatedNegativeProfile b [] b
  | single {start previous b k : ℕ} {rest : List (ℕ × ℕ)}
      (tail : IsolatedNegativeProfile start rest previous)
      (h : 1 ≤ incomingCost previous b k) :
      IsolatedNegativeProfile start ((b,k)::rest) b
  | pair {start previous middle b j k : ℕ} {rest : List (ℕ × ℕ)}
      (tail : IsolatedNegativeProfile start rest previous)
      (hsmall : 1 ≤ incomingCost previous middle j) (hlarge : incomingCost middle b k ≤ -1) :
      IsolatedNegativeProfile start ((b,k)::(middle,j)::rest) b

/-- The normalized product preserves the symmetric cone and grows faster
than the Laurent scale whenever the interval list is nonempty. -/
def ConeCertificate (z : ℚˣ) (start finish : ℕ) (intervals : List (ℕ × ℕ)) : Prop :=
  ∃ q : QMatrix,
    PointCertificate z start finish ((intervals.map (fun p => run p.1 p.2)).prod)
      (intervals.map intervalOrder).sum q ∧
    ∀ w, symmetricCone w →
      let out := q *ᵥ w
      let scale := radius^(intervals.map intervalOrder).sum * |w 0|
      symmetricCone out ∧ scale ≤ |out 0| ∧ (intervals ≠ [] → scale < |out 0|)

theorem ConeCertificate.of_growth {z : ℚˣ} {start finish : ℕ} {intervals : List (ℕ × ℕ)}
    {q : QMatrix}
    (hq : PointCertificate z start finish ((intervals.map (fun p => run p.1 p.2)).prod)
      (intervals.map intervalOrder).sum q)
    (hg : ∀ w, symmetricCone w → symmetricCone (q *ᵥ w) ∧
      radius^(intervals.map intervalOrder).sum * |w 0| < |(q *ᵥ w) 0|) :
    ConeCertificate z start finish intervals := by
  refine ⟨q,hq,?_⟩
  intro w hw
  obtain ⟨hc,hlt⟩ := hg w hw
  exact ⟨hc,hlt.le,fun _ => hlt⟩

theorem ConeCertificate.append {z : ℚˣ} {start middle finish : ℕ}
    {outer inner : List (ℕ × ℕ)} (ha : ConeCertificate z middle finish outer)
    (hb : ConeCertificate z start middle inner) : ConeCertificate z start finish (outer++inner) := by
  obtain ⟨q,hq,hu⟩ := ha
  obtain ⟨p,hp,hv⟩ := hb
  refine ⟨q * p, ?_, ?_⟩
  · simpa only [List.map_append, List.prod_append, List.sum_append] using hq.mul hp
  · intro w hw
    obtain ⟨h1,hL,hL'⟩ := hv w hw
    obtain ⟨h2,hU,hU'⟩ := hu (p *ᵥ w) h1
    simp only [← Matrix.mulVec_mulVec, List.map_append, List.sum_append, pow_add, mul_assoc]
    have hpos : 0 < radius^(outer.map intervalOrder).sum := pow_pos radius_pos _
    have hweak := mul_le_mul_of_nonneg_left hL hpos.le
    refine ⟨h2,hweak.trans hU,?_⟩
    intro hne
    by_cases ho : outer = []
    · have hi : inner ≠ [] := by simpa only [ho,List.nil_append] using hne
      exact (mul_lt_mul_of_pos_left (hL' hi) hpos).trans_le hU
    · exact hweak.trans_lt (hU' ho)

theorem ConeCertificate.ne_one {z : ℚˣ} {b : ℕ} {intervals : List (ℕ × ℕ)}
    (h : ConeCertificate z b b intervals) (hz : |(z : ℚ)| = radius) (hne : intervals ≠ []) :
    ((intervals.map (fun p => run p.1 p.2)).prod) ≠ 1 := by
  obtain ⟨q,hq,hv⟩ := h
  have hseed : symmetricCone (![1,0,0] : Vector) := by norm_num [symmetricCone]
  have hlt := (hv _ hseed).2.2 hne
  apply hq.ne_one_of_coordinate hz
  simpa only [Matrix.cons_val_zero, abs_one, mul_one] using hlt

theorem ConeCertificate.fold_ne_one_of_rotation {z : ℚˣ} {b : ℕ}
    {intervals : List (ℕ × ℕ)} (h : ConeCertificate z b b intervals)
    (hz : |(z : ℚ)| = radius) (hne : intervals ≠ [])
    (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator ≠ b.generator))
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals)) :
    rho (foldFree (signedSyllableWord (x::xs))) ≠ 1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [varyingTurns_matrix]
  exact h.ne_one hz hne

private theorem prepend_growth {q p : QMatrix} {e d : ℕ}
    (hq : ∀ w, symmetricCone w → symmetricCone (q *ᵥ w) ∧
      radius^e * |w 0| < |(q *ᵥ w) 0|)
    (hp : ∀ w, symmetricCone w → symmetricCone (p *ᵥ w) ∧
      radius^d * |w 0| ≤ |(p *ᵥ w) 0|) (w : Vector) (hw : symmetricCone w) :
    symmetricCone ((q * p) *ᵥ w) ∧ radius^(e+d) * |w 0| < |((q * p) *ᵥ w) 0| := by
  rw [← Matrix.mulVec_mulVec, pow_add, mul_assoc]
  obtain ⟨hc,hinner⟩ := hp w hw
  obtain ⟨hout,houter⟩ := hq (p *ᵥ w) hc
  exact ⟨hout, (mul_le_mul_of_nonneg_left hinner (pow_nonneg radius_pos.le _)).trans_lt houter⟩

theorem isolated_profile_at_point (z : ℚˣ) (hz : |(z : ℚ)|=radius)
    {start finish : ℕ} {intervals : List (ℕ × ℕ)}
    (h : IsolatedNegativeProfile start intervals finish) : ConeCertificate z start finish intervals := by
  induction h with
  | nil =>
    refine ⟨1,by simp [PointCertificate],?_⟩
    intro w hw
    simpa using hw
  | @single previous b k rest ht hs ih =>
    obtain ⟨q,hq,hv⟩ := ih
    let p := pointTransfer z (pointCoupling z previous b k) k
    refine ⟨p * q,(PointCertificate.interval z hz previous b k).mul hq,?_⟩
    have hstep (w : Vector) (hw : symmetricCone w) :
        symmetricCone (p *ᵥ w) ∧ radius^(2 * k+1) * |w 0| < |(p *ᵥ w) 0| := by
      obtain ⟨hc,_,hg⟩ := small_coupling_step hz _ k (coupling_small hz hs) w hw
      exact ⟨hc,hg⟩
    intro w hw
    obtain ⟨hc,hlt⟩ := prepend_growth hstep (fun v hv₀ => ⟨(hv v hv₀).1, (hv v hv₀).2.1⟩) w hw
    exact ⟨hc,hlt.le,fun _ => hlt⟩
  | @pair previous middle b j k rest ht hs hl ih =>
    obtain ⟨q,hq,hv⟩ := ih
    let p₁ := pointTransfer z (pointCoupling z previous middle j) j
    let p₂ := pointTransfer z (pointCoupling z middle b k) k
    refine ⟨(p₂ * p₁) * q, ?_, ?_⟩
    · simpa only [List.map_cons, List.prod_cons, List.sum_cons, intervalOrder, Nat.add_assoc,
        mul_assoc] using
          ((PointCertificate.interval z hz middle b k).mul
            (PointCertificate.interval z hz previous middle j)).mul hq
    · have hpair (w : Vector) (hw : symmetricCone w) :
          symmetricCone ((p₂ * p₁) *ᵥ w) ∧
          radius^((2 * k+1)+(2 * j+1)) * |w 0| < |((p₂ * p₁) *ᵥ w) 0| := by
        obtain ⟨hc,hr,hg⟩ := small_coupling_step hz _ j (coupling_small hz hs) w hw
        obtain ⟨hc',hg'⟩ := large_coupling_step hz _ k (coupling_large hz hl) (p₁ *ᵥ w) hc hr
        rw [← Matrix.mulVec_mulVec, pow_add, mul_assoc]
        exact ⟨hc', (mul_le_mul_of_nonneg_left hg.le (pow_nonneg radius_pos.le _)).trans_lt hg'⟩
      intro w hw
      obtain ⟨hc,hlt⟩ := prepend_growth hpair (fun v hv₀ => ⟨(hv v hv₀).1, (hv v hv₀).2.1⟩) w hw
      have hlt' : radius^((((b,k)::(middle,j)::rest).map intervalOrder).sum) * |w 0| <
          |(((p₂ * p₁) * q) *ᵥ w) 0| := by
        simpa only [List.map_cons, List.sum_cons, intervalOrder, Nat.add_assoc] using hlt
      exact ⟨hc,hlt'.le,fun _ => hlt'⟩

/-- Every nonempty closed profile of the indicated pairs and single
positive-cost intervals is detected at either rational point. -/
theorem isolatedNegative_raw_ne_one (z : ℚˣ) (hz : |(z : ℚ)|=(1 / 10 : ℚ))
    (b : ℕ) (intervals : List (ℕ × ℕ)) (hne : intervals ≠ [])
    (h : IsolatedNegativeProfile b intervals b) :
    ((intervals.map (fun p => run p.1 p.2)).prod) ≠ 1 :=
  (isolated_profile_at_point z hz h).ne_one hz hne

theorem isolatedNegative_fold_ne_one_of_rotation (z : ℚˣ) (hz : |(z : ℚ)|=(1 / 10 : ℚ))
    (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator ≠ b.generator))
    (b : ℕ) (intervals : List (ℕ × ℕ)) (hne : intervals ≠ [])
    (h : IsolatedNegativeProfile b intervals b)
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals)) :
    rho (foldFree (signedSyllableWord (x::xs))) ≠ 1 :=
  (isolated_profile_at_point z hz h).fold_ne_one_of_rotation hz hne x xs ha hturns

end

end Burau4.ExteriorOddEndpoint
