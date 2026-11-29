import Proofs.ExteriorOddIsolatedNegative

/-! A max norm on the first two coordinates handles a terminal run
of arbitrary nonpositive costs at either rational point. -/

namespace Burau4.ExteriorOddEndpoint

open CubePingPong
open scoped Matrix

noncomputable section

private abbrev radius : ℚ := 1 / 10
private abbrev QMatrix := Matrix (Fin 3) (Fin 3) ℚ
private abbrev Vector := Fin 3 → ℚ

private theorem radius_pos : 0 < radius := by norm_num
private theorem radius_le_one : radius ≤ 1 := by norm_num

private def pointNorm (w : Vector) : ℚ := max |w 0| |w 1|

private def normCone (w : Vector) : Prop :=
  0 < pointNorm w ∧ |w 2| ≤ 5 * pointNorm w

private theorem normCone_of_symmetricCone {w : Vector} (h : symmetricCone w) : normCone w := by
  have hle : |w 0| ≤ pointNorm w := le_max_left _ _
  exact ⟨h.1.trans_le hle, by linarith only [h.2.2,h.1,hle]⟩

private theorem nonpositive_transfer {z : ℚ} (hz : |z| = radius) (r : ℚ) (k : ℕ)
    (hr : 1 ≤ |r|) (w : Vector) (hw : normCone w) :
    let out := pointTransfer z r k *ᵥ w
    normCone out ∧ radius^(2*k+1) * pointNorm w < pointNorm out := by
  let out := pointTransfer z r k *ᵥ w
  let n := pointNorm w
  let m := pointNorm out
  change normCone out ∧ radius^(2*k+1) * n < m
  have hn : 0 < n := hw.1
  have hv : |w 2| ≤ 5*n := hw.2
  have hu : |w 0| ≤ n := le_max_left _ _
  have hu' : |out 0| ≤ m := le_max_left _ _
  have hy' : |out 1| ≤ m := le_max_right _ _
  obtain ⟨_,hc,hy,_,hV⟩ := pointTransfer_centered_bounds hz r k w
  change |out 0-r*w 1| ≤ _ at hc
  change _ ≤ |out 1| at hy
  change out 2 = r*w 1 at hV
  have hgrow : (3/8 : ℚ)*n ≤ m := by
    by_cases h : n/2 ≤ |w 0|
    · linarith only [h,hn,hy,hv,hy']
    · have hsmall : |w 0| < n/2 := lt_of_not_ge h
      have hY : n = |w 1| := by
        unfold n pointNorm
        apply max_eq_right
        by_contra hnle
        have hbad : n = |w 0| := max_eq_left (le_of_lt (lt_of_not_ge hnle))
        linarith only [hsmall,hn,hbad]
      have hrY : n ≤ |r*w 1| := by
        rw [hY, abs_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (abs_nonneg (w 1))
      have htri := abs_sub_abs_le_abs_add (r*w 1) (out 0-r*w 1)
      rw [add_comm (r*w 1), sub_add_cancel] at htri
      linarith only [hn,hsmall,hv,hrY,hc,htri,hu']
  have hVbound : |out 2| ≤ |out 0|+|out 0-r*w 1| := by
    have hh := abs_sub (out 0) (out 0-r*w 1)
    rw [sub_sub_cancel] at hh
    rwa [hV]
  have hcone : normCone out := by
    change 0 < m ∧ |out 2| ≤ 5*m
    exact ⟨by linarith only [hn,hgrow], by linarith only [hVbound,hu',hc,hu,hv,hgrow,hn]⟩
  have hs : radius^(2*k+1) ≤ radius := by
    rw [pow_succ']
    exact mul_le_of_le_one_right radius_pos.le (pow_le_one₀ radius_pos.le radius_le_one)
  have hm := mul_le_mul_of_nonneg_right hs hn.le
  norm_num at hm
  exact ⟨hcone,by linarith only [hm,hgrow,hn]⟩

/-- The incoming costs of this interval list are all at most zero. -/
abbrev NonpositiveRun := RationalProfile (fun previous b k => incomingCost previous b k ≤ 0)

private theorem nonpositive_run_at_point (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    {start finish : ℕ} {intervals : List (ℕ × ℕ)}
    (h : NonpositiveRun start intervals finish) :
    ∃ q : QMatrix,
      PointCertificate z start finish ((intervals.map (fun p => run p.1 p.2)).prod)
        (intervals.map intervalOrder).sum q ∧
      ∀ w, normCone w →
        let out := q *ᵥ w
        let scale := radius^(intervals.map intervalOrder).sum * pointNorm w
        normCone out ∧ scale ≤ pointNorm out ∧ (intervals ≠ [] → scale < pointNorm out) := by
  induction h with
  | nil =>
    refine ⟨1,by simp [PointCertificate],?_⟩
    intro w hw
    simpa using hw
  | @cons previous b k rest ht hc ih =>
    obtain ⟨q,hq,hv⟩ := ih
    let p := pointTransfer z (pointCoupling z previous b k) k
    refine ⟨p*q,(PointCertificate.interval z hz previous b k).mul hq,?_⟩
    have hr : 1 ≤ |pointCoupling z previous b k| := by
      rw [coupling_abs hz]
      simpa only [zpow_zero] using zpow_le_zpow_right_of_le_one₀ radius_pos radius_le_one hc
    intro w hw
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨hcone,hbound,_⟩ := hv w hw
    obtain ⟨hout,hgain⟩ := nonpositive_transfer hz _ k hr (q *ᵥ w) hcone
    have hpre : 0 ≤ radius^(2*k+1) := pow_nonneg radius_pos.le _
    have hlt : radius^((((b,k)::rest).map intervalOrder).sum)*pointNorm w <
        pointNorm (p *ᵥ (q *ᵥ w)) := by
      simpa only [List.map_cons,List.sum_cons,intervalOrder,pow_add,mul_assoc] using
        (mul_le_mul_of_nonneg_left hbound hpre).trans_lt hgain
    exact ⟨hout,hlt.le,fun _ => hlt⟩

private theorem certified_norm_ne_one {z : ℚˣ} (hz : |(z : ℚ)| = radius)
    {b : ℕ} {raw : M} {d : ℕ} {q : QMatrix}
    (hq : PointCertificate z b b raw d q)
    (hg : radius^d < pointNorm (q *ᵥ (![1,0,0] : Vector))) : raw ≠ 1 := by
  intro hid
  rw [hq.eq_smul_of_eq_one hz hid] at hg
  have habs : |(-(z : ℚ))^d| = radius^d := by rw [abs_pow,abs_neg,hz]
  have hh : radius^d < |(-(z : ℚ))^d| := by
    simpa only [pointNorm, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero,
      abs_zero, max_eq_left (abs_nonneg ((-(z : ℚ))^d))] using hg
  rw [habs] at hh
  exact (lt_irrefl _ hh)

/-- A certified prefix can be followed by an unrestricted run of
nonpositive incoming costs. This includes any cyclic profile whose
positive costs form a single block. -/
theorem nonpositiveSuffix_raw_ne_one (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    (b middle : ℕ) (initial terminal : List (ℕ × ℕ)) (hne : terminal++initial ≠ [])
    (hprefix : ConeCertificate z b middle initial) (hsuffix : NonpositiveRun middle terminal b) :
    (((terminal++initial).map (fun p => run p.1 p.2)).prod) ≠ 1 := by
  obtain ⟨p,hp,hv⟩ := hprefix
  obtain ⟨q,hq,hu⟩ := nonpositive_run_at_point z hz hsuffix
  let seed : Vector := ![1,0,0]
  have hseed : symmetricCone seed := by norm_num [seed,symmetricCone]
  obtain ⟨hm,hL,hL'⟩ := hv seed hseed
  obtain ⟨_,hU,hU'⟩ := hu (p *ᵥ seed) (normCone_of_symmetricCone hm)
  have hn : |(p *ᵥ seed) 0| ≤ pointNorm (p *ᵥ seed) := le_max_left _ _
  have hs : 0 < radius^(terminal.map intervalOrder).sum := pow_pos radius_pos _
  have hbase : |seed 0| = 1 := abs_one
  rw [hbase,mul_one] at hL hL'
  rw [List.map_append,List.prod_append]
  apply certified_norm_ne_one hz (hq.mul hp)
  rw [← Matrix.mulVec_mulVec,pow_add]
  by_cases hnil : terminal = []
  · have hpre : initial ≠ [] := by simpa only [hnil,List.nil_append] using hne
    exact (mul_lt_mul_of_pos_left ((hL' hpre).trans_le hn) hs).trans_le hU
  · exact (mul_le_mul_of_nonneg_left (hL.trans hn) hs.le).trans_lt (hU' hnil)

theorem nonpositiveSuffix_fold_ne_one_of_rotation (z : ℚˣ) (hz : |(z : ℚ)| = radius)
    (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator ≠ b.generator))
    (b middle : ℕ) (initial terminal : List (ℕ × ℕ)) (hne : terminal++initial ≠ [])
    (hprefix : ConeCertificate z b middle initial) (hsuffix : NonpositiveRun middle terminal b)
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns (terminal++initial))) :
    rho (foldFree (signedSyllableWord (x::xs))) ≠ 1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [varyingTurns_matrix]
  exact nonpositiveSuffix_raw_ne_one z hz b middle initial terminal hne hprefix hsuffix

end

end Burau4.ExteriorOddEndpoint
