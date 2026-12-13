import Proofs.CompassSeparated
import Proofs.CompassPairs
import Proofs.CompassObstructions

/-! The faithfulness question indexed by the count of Q steps.
Each index gives a finite set even without a prescribed length cutoff. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

/-- Recover a proposed length from the complementary word. Truncation
is harmless because the identity used to derive this is necessary. -/
def recover (r : List Bool) : ℕ :=
  (r.length + 3*low false false r - (2*r.count true + 3*(opposite r).natTrailingDegree)) / 4

theorem Square.recover_gap {r : List Bool} {n : ℕ}
    (h : Square (List.replicate n true ++ r)) : recover r = n := by
  have := h.forced
  unfold recover
  omega

structure RunTests (l : List Bool) : Prop where
  cut : ∀ n r, List.replicate n true ++ r = l →
    2*(n : ℤ) + r.length + r.count true + 3 = 3*(scanMoment r).2.2.2 ∧
    recover r = n ∧ centerGap r = n ∧
    reflect (2 * high l + 2) (link r) = link r ∧ n ≤ low false false r ∧
    (l.count false < l.count true → n < low false false r)
  colors : 2*(l.length : ℤ) + 2*l.count false + dispersion none l + 12*badPairs l =
    2*(l.count false : ℤ)^2
  separated : ∀ i j, j ≤ i → ¬ Flow i j l

theorem run_tests {l : List Bool} (h : Square l) (ho : l.length % 2 = 1) : RunTests l := by
  constructor
  · rintro n r rfl
    exact ⟨h.scan_gap,h.recover_gap,h.center_gap,h.reciprocal,h.p_gap ho,h.major_run⟩
  · rw [← spread_eq none h.closed]
    exact h.pair_identity
  · exact fun _ _ he f => f.no_square he h

def stratum (m : ℕ) : Set (List Bool) :=
  {l | l.count false = m ∧ m < l.count true ∧ l.length + m ≤ m^2 ∧
    Candidate l ∧
    ∀ r, l ~r r → RunTests r ∧ RunTests (flip r) ∧ RunTests r.reverse ∧ RunTests (back r)}

theorem stratum_finite (m : ℕ) : (stratum m).Finite :=
  finite_by_length (m^2 - m) (fun _ hl => by have := hl.2.2.1; omega)

theorem Square.mem_stratum {l : List Bool} (h : Square l)
    (hn : 3 ≤ l.length) (ho : l.length % 2 = 1) (hm : l.count false < l.count true) :
    l ∈ stratum (l.count false) := by
  refine ⟨rfl,hm,h.short,candidate h hn ho,?_⟩
  intro r hr
  have hh := h.rotate hr
  have he : r.length % 2 = 1 := hr.perm.length_eq ▸ ho
  exact ⟨run_tests hh he,run_tests hh.flip_dir (by simpa [flip] using he),
    run_tests hh.rev (by simpa using he),run_tests hh.backwards (by simpa [back] using he)⟩

theorem length_min {l : List Bool} (hl : Candidate l) : 25 ≤ l.length := by
  have he := visits_sum none l
  simp [visits,next] at he
  have hh := hl.2.2.2.1
  have := hh none
  have := hh (some false)
  have := hh (some true)
  have hb := hl.2.2.1
  omega

theorem six_le {m : ℕ} {l : List Bool} (hl : l ∈ stratum m) : 6 ≤ m := by
  have := length_min hl.2.2.2.1
  have hb := hl.2.2.1
  by_contra! h
  have := Nat.pow_le_pow_left (show m ≤ 5 by omega) 2
  have : 0 < m := by
    by_contra! hz
    rw [show m = 0 by omega,show (0 : ℕ)^2 = 0 from rfl] at hb
    omega
  omega

theorem stratum_six {l : List Bool} (hl : l ∈ stratum 6) :
    l.length = 27 ∧ dispersion none l = 6 := by
  have he := hl.1
  have hb := hl.2.2.1
  have hc := hl.2.2.2.1
  have := length_min hc
  have := hc.2.2.1
  have hd := hc.1
  unfold Closed at hd
  have := counts l
  have hn : l.length = 27 := by omega
  refine ⟨hn,?_⟩
  have hp : 0 ≤ dispersion none l := by
    unfold dispersion
    obtain ⟨a,b,c⟩ := visits none l
    dsimp only
    positivity
  have hk := (hl.2.2.2.2 l (List.IsRotated.refl l)).1.colors
  rw [hn,he] at hk
  norm_num at hk
  omega

/-- A nonzero trace discrepancy on every finite stratum is necessary
and sufficient. The index m remains unbounded. -/
theorem faithful_iff_strata :
    Faithful ↔ ∀ m, ∀ l ∈ stratum m, (pencil l).trace ≠ X ^ high l := by
  constructor
  · intro hf m l hl he
    have hc := hl.2.2.2.1
    exact faithful_iff_candidates.mp hf _ hc ((trace_iff hc.1 hc.2.2.1).mp he)
  · intro ht
    apply faithful_iff_binary.mpr
    intro l hc hn ho he
    have h : Square l := ⟨hc,by omega,he⟩
    have hh := counts l
    rcases lt_or_ge (l.count false) (l.count true) with hm|hm
    · exact ht _ _ (h.mem_stratum hn ho hm) ((trace_iff hc ho).mpr he)
    · have hlen : (flip l).length = l.length := List.length_map _
      have hf := h.flip_dir
      have hm' : (flip l).count false < (flip l).count true := by
        rw [(flip_counts _).1,(flip_counts _).2]
        omega
      exact ht _ _ (hf.mem_stratum (by omega) (by omega) hm')
        ((trace_iff hf.closed (by omega)).mpr hf.eq)


/-- In the first possible stratum every pair of minority steps,
even nonconsecutive ones, must avoid two signed lengths. -/
theorem six_exclusion {l : List Bool} (hl : l ∈ stratum 6)
    (u s v : List Bool) (he : l = u ++ false :: (s ++ false :: v)) :
    signedLength s ≠ 2 ∧ signedLength s ≠ 3 := by
  obtain ⟨hn,hd⟩ := stratum_six hl
  have hk := (hl.2.2.2.2 l (List.IsRotated.refl l)).1.colors
  rw [hn,hd,hl.1] at hk
  norm_num at hk
  have hz : badPairs l = 0 := by omega
  rw [he] at hz
  exact ⟨fun h => (pair_inside u s v (.inl h)).ne' hz,
    fun h => (pair_inside u s v (.inr h)).ne' hz⟩

end
end Burau4.Compass
