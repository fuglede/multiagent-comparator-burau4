import Proofs.CompassSlotNormal
import Proofs.CompassRayCriteria

/-! A finite criterion for each minority count. The predicted
column uses only letter counts and the existing four-integer scan. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def phaseIndices (w : List Bool) : ℕ × ℕ :=
  let v := scanMoment w
  let t := (residue w : ℤ)
  let s := (2*((w.length : ℤ)+w.count true)+t)/3
  let d := v.2.2.1 + (t-1)*v.1
  (((s-d)/2).toNat,((s+d)/2).toNat)

theorem corner_prediction {w : List Bool} (hz : pencil w 0 0 = 0) :
    planeSum w = phase w (phaseIndices w).1 ∧ planeTwist w = phase w (phaseIndices w).2 := by
  obtain ⟨ha,hb⟩ := corner_phases hz
  have he := (phase_center hz ha hb).2
  have hp := (corner_indices hz ha hb).2.2
  have hh : pos w 2 = coord w 2 + ((residue w : ℤ)-1)*coord w 0 := by
    rcases corner_endpoint hz with ⟨h,h'⟩|⟨h,h'⟩ <;> unfold deltaPos at h' <;>
      rw [h] <;> linarith
  have hi : phaseIndices w = ((planeSum w).natDegree,(planeTwist w).natDegree) := by
    simp only [phaseIndices,scanMoment_spec,Prod.mk.injEq,← hh]
    unfold residue at *
    omega
  rw [hi]
  exact ⟨ha,hb⟩

def phaseTests (w : List Bool) : Prop :=
  OpenSlot.Clear w ∧ Ray.Tests false w ∧
  (let q := (w.count false : ℤ)
   2*(w.length : ℤ) + 2*residue w + spread (anchored w) + 12*badPairs (anchored w) =
     2*q^2 + (if coord w 0 = 1 then 2*q+2 else -2*q))

theorem phase_tests {w : List Bool} (hz : pencil w 0 0 = 0)
    (hm : ShortestCorner w) (he : OpenSlot.Extreme w) : phaseTests w :=
  ⟨OpenSlot.clear hz hm he,Ray.open_tests hm hz,corner_pairs hz⟩

def phaseFamily (m : ℕ) : Set (List Bool) :=
  {w | minority w = m ∧ w.length ≤ m^2+m ∧ 4 ≤ internalChanges w ∧
    w ∈ openRuns (internalChanges w + 1) ∧ phaseTests w ∧ phaseTests (flip w)}

theorem phaseFamily_finite (m : ℕ) : (phaseFamily m).Finite :=
  finite_by_length (m^2+m) (fun _ hw => hw.2.1)

theorem phase_witness (hf : ¬ Faithful) :
    ∃ m, 4 ≤ m ∧ ∃ w ∈ phaseFamily m, pencil w 0 0 = 0 := by
  rw [faithful_iff_corner] at hf
  push Not at hf
  obtain ⟨l,hl⟩ := hf
  have he : ∃ n, ∃ w : List Bool, pencil w 0 0 = 0 ∧ w.length = n := ⟨_,l,hl,rfl⟩
  classical
  let s := {w : List Bool | pencil w 0 0 = 0 ∧ w.length = Nat.find he}
  have hs : s.Finite := finite_by_length (Nat.find he) (fun _ hz => hz.2.le)
  obtain ⟨w,⟨hz,hn⟩,hmax⟩ := hs.exists_maximal (Nat.find_spec he)
  have hm : ShortestCorner w := by
    intro r hr
    rw [hn]
    exact Nat.find_min' he ⟨r,hr,rfl⟩
  have ht : OpenSlot.Extreme w := .inl fun z h hlen hlt =>
    hlt.not_ge (hmax (y := z) ⟨h,hlen.symm.trans hn⟩ hlt.le)
  have hu : ShortestCorner (flip w) := fun r h => by simpa [flip] using hm r h
  refine ⟨_,corner_four_minority hz,w,?_,hz⟩
  exact ⟨rfl,corner_short_minority hz,corner_four_changes hz,
    ⟨rfl,hm.by_changes hz,corner_three hz,remaining hz,corner_partition hz⟩,
    phase_tests hz hm ht,phase_tests ((flip_corner w).mpr hz) hu ht.flip_dir⟩

theorem faithful_iff_predicted :
    Faithful ↔ ∀ m, 4 ≤ m → ∀ w ∈ phaseFamily m,
      planeSum w = phase w (phaseIndices w).1 → planeTwist w ≠ phase w (phaseIndices w).2 := by
  refine ⟨fun h _ _ w _ a b => corner_ne h w (corner_of_phases a b),fun h => ?_⟩
  by_contra hf
  obtain ⟨m,hm,w,hw,hz⟩ := phase_witness hf
  exact h m hm w hw (corner_prediction hz).1 (corner_prediction hz).2

end
end Burau4.Compass
