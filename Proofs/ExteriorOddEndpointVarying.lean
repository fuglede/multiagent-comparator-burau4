import Proofs.ExteriorOddEndpoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Odd negative runs with varying positive magnitudes and noncancelling rises. -/

namespace Burau4.ExteriorOddEndpoint

open LaurentLeadingProducts CubePingPong Polynomial
open scoped Matrix

noncomputable section

private abbrev Pol := Polynomial ℤ

private theorem sign_mod (b : ℕ) : magnitudeSign b = (-1) ^ ((b+1)%2) := by
  unfold magnitudeSign
  calc
    _ = (-1 : ℤ)^((b+1)%2+2*((b+1)/2)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, show (-1 : ℤ)^2=1 by decide, one_pow, mul_one]

private theorem zero_cost_sign (prev b k : ℕ)
    (hd : (0 : ℤ) = 1+(prev : ℤ)-(b : ℤ)+3*(k : ℤ)) (hk : k%2=1) :
    magnitudeSign b = magnitudeSign prev := by
  have hmod : (b+1)%2 = (prev+1)%2 := by omega
  simp only [sign_mod, hmod]

/-- Boundary weights are recorded in action order, while the intervals
are listed in written matrix order. A zero incoming cost is allowed when
the number of removed negative pairs is odd. -/
inductive RiseProfile : ℕ → List (ℕ × ℕ) → ℕ → Prop where
  | nil (b : ℕ) : RiseProfile b [] b
  | cons {start prev b k d : ℕ} {rest : List (ℕ × ℕ)}
      (tail : RiseProfile start rest prev)
      (cost : (d : ℤ) = 1+(prev : ℤ)-(b : ℤ)+3*(k : ℤ))
      (positiveTie : d=0 → k%2=1) :
      RiseProfile start ((b,k)::rest) b

private def aligned (b : ℕ) (v : Fin 3 → ℤ) : Prop :=
  v 1 ≠ 0 ∧ 0 ≤ (-magnitudeSign b) * v 0 * v 1

private theorem varying_preserves (prev b k d : ℕ) (v : Fin 3 → ℤ)
    (hd : (d : ℤ) = 1+(prev : ℤ)-(b : ℤ)+3*(k : ℤ))
    (hodd : d=0 → k%2=1) (hv : aligned prev v) :
    aligned b (constant (varying (magnitudeSign b) k d) *ᵥ v) := by
  let w := constant (varying (magnitudeSign b) k d) *ᵥ v
  let e : ℤ := if d=0 then 1 else 0
  have hX : w 0 = -(v 1) := by
    simp [w, constant_varying, dotProduct, Fin.sum_univ_three]
  have hU : w 1 = magnitudeSign b * v 1 - e * v 0 := by
    simp [w, e, constant_varying, dotProduct, Fin.sum_univ_three]
    ring
  have hnonneg : 0 ≤ e * ((-magnitudeSign b)*v 0*v 1) := by
    by_cases he : d=0
    · have hs := zero_cost_sign prev b k (by simpa [he] using hd) (hodd he)
      simpa [e, he, hs] using hv.2
    · simp [e, he]
  have hpositive : 0 < (-magnitudeSign b) * w 0 * w 1 := by
    rw [hX, hU]
    calc
      _ = (magnitudeSign b*magnitudeSign b)*(v 1*v 1) +
          e * ((-magnitudeSign b)*v 0*v 1) := by ring
      _ = (v 1*v 1) + e * ((-magnitudeSign b)*v 0*v 1) := by rw [sign_square, one_mul]
      _ > 0 := add_pos_of_pos_of_nonneg (mul_self_pos.mpr hv.1) hnonneg
  change aligned b w
  refine ⟨?_, hpositive.le⟩
  intro hn
  rw [hn, mul_zero] at hpositive
  exact (lt_irrefl _ hpositive)

private theorem varying_certificate (previous b k d : ℕ)
    (hd : (d : ℤ) = 1+(previous : ℤ)-(b : ℤ)+3*(k : ℤ)) :
    Normalizes (boundaryFrame b).transpose (boundaryFrame previous).transpose
      (reverse (run b k)).transpose (2*k+1) (correction b)
      (varying (magnitudeSign b) k d).transpose := by
  have h := (congrArg Matrix.transpose (varying_interpreted previous b k d hd)).symm
  simpa only [Normalizes, Matrix.transpose_mul, Matrix.transpose_smul,
    show embed (varying (magnitudeSign b) k d).transpose =
      (embed (varying (magnitudeSign b) k d)).transpose from rfl] using h

def intervalOrder (p : ℕ × ℕ) : ℕ := 2*p.2+1

private theorem profile_certificate {start finish : ℕ} {intervals : List (ℕ × ℕ)}
    (h : RiseProfile start intervals finish) :
    ∃ (p : P) (c : Pol),
      Normalizes (boundaryFrame finish).transpose (boundaryFrame start).transpose
        (reverse (intervals.map (fun x => run x.1 x.2)).prod).transpose
        (intervals.map intervalOrder).sum c p.transpose ∧
      ∀ v, aligned start v → aligned finish (constant p *ᵥ v) := by
  induction h with
  | nil =>
    refine ⟨1,1,by simp [Normalizes], ?_⟩
    intro v hv
    simpa using hv
  | @cons prev b k d rest profile hd hodd ih =>
    obtain ⟨p,c,hp,ha⟩ := ih
    refine ⟨varying (magnitudeSign b) k d * p, c * correction b, ?_, ?_⟩
    · simpa only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
        Matrix.transpose_mul, intervalOrder, Nat.add_comm] using
          hp.mul (varying_certificate prev b k d hd)
    · intro v hv
      rw [map_mul, ← Matrix.mulVec_mulVec]
      exact varying_preserves prev b k d _ hd hodd (ha v hv)

/-- Any nonempty closed profile with nonnegative costs and noncancelling
zero costs is detected, even with varying positive magnitudes. -/
theorem varying_raw_ne_one (b : ℕ) (intervals : List (ℕ × ℕ))
    (hne : intervals ≠ []) (h : RiseProfile b intervals b) :
    (intervals.map (fun x => run x.1 x.2)).prod ≠ 1 := by
  obtain ⟨p,c,hp,ha⟩ := profile_certificate h
  have hpos : 0 < (intervals.map intervalOrder).sum := by
    cases intervals with
    | nil => exact (hne rfl).elim
    | cons p rest =>
      simp only [List.map_cons, List.sum_cons, intervalOrder]
      omega
  have hseed : aligned b (![0,1,0] : Fin 3 → ℤ) := by norm_num [aligned]
  have hz := ha _ hseed
  have hlead : constant p.transpose ≠ 0 := by
    intro hzT
    change (constant p).transpose = 0 at hzT
    have hp0 := Matrix.transpose_injective (hzT.trans Matrix.transpose_zero.symm)
    simp [hp0, aligned] at hz
  intro hid
  apply hp.ne_one (by simpa using boundaryFrame_det b) hpos hlead
  simp [hid]

def varyingTurns (intervals : List (ℕ × ℕ)) : List (ℕ × Bool) :=
  intervals.flatMap fun p => runTurns p.1 p.2

private theorem varyingTurns_matrix (intervals : List (ℕ × ℕ)) :
    ((varyingTurns intervals).map signedBlockMatrix).prod =
      (intervals.map (fun x => run x.1 x.2)).prod := by
  induction intervals with
  | nil => simp [varyingTurns]
  | cons p rest ih =>
    simp only [varyingTurns, List.flatMap_cons] at ih ⊢
    simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, ih,
      runTurns_matrix]

theorem varying_fold_ne_one_of_rotation (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x :: xs) ++ [x]).IsChain (fun a b => a.generator ≠ b.generator))
    (b : ℕ) (intervals : List (ℕ × ℕ)) (hne : intervals ≠ [])
    (h : RiseProfile b intervals b)
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals)) :
    rho (foldFree (signedSyllableWord (x :: xs))) ≠ 1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [varyingTurns_matrix]
  exact varying_raw_ne_one b intervals hne h

end

end Burau4.ExteriorOddEndpoint
