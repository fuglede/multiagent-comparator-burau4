import Proofs.CompassMatchCancel

/-! For any fixed alternating triple of slots there are at most two common increments, or the whole ray returns. The latter case has an exact test on the fixed pieces. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


namespace Frame

variable {f : Frame} {a b c i j k : ℕ}

theorem paired_shift (hp : f.paired) :
    f.returns a b c k ↔ f.returns a b c 0 := by
  simp only [returns,test_iff,Nat.add_zero]
  rcases hp with ⟨hz,hv⟩|⟨hu,hw⟩
  · rw [first_pair hz hv]
    exact ⟨fun h => by_contra fun hn => lift_ne _ hn h,fun h => by rw [h,lift_zero]⟩
  · rw [second_pair hu hw]
    exact ⟨fun h => by_contra fun hn => lift_ne _ hn h,fun h => by rw [h,lift_zero]⟩

theorem classify (f : Frame) (a b c : ℕ) :
    (∃ i j k : ℕ, i < j ∧ j < k ∧ f.returns a b c i ∧ f.returns a b c j ∧ f.returns a b c k)
    ↔ f.returns a b c 0 ∧ f.paired := by
  constructor
  · rintro ⟨i,j,k,hij,hjk,hi,hj,hk⟩
    have hh (t : ℕ) (ht : i ≤ t) (h : f.returns a b c t) :
        f.returns (a+i) (b+i) (c+i) (t-i) := by simpa [returns,Nat.add_assoc,ht] using h
    have hp := three_pairs (f := f) (a := a+i) (b := b+i) (c := c+i) (i := j-i) (j := k-i)
      (by omega) (by omega) hi (hh j hij.le hj) (hh k (hij.trans hjk).le hk)
    exact ⟨(paired_shift hp).mp hi,hp⟩
  · rintro ⟨hr,hp⟩
    exact ⟨0,1,2,by decide,by decide,hr,(paired_shift hp).mpr hr,(paired_shift hp).mpr hr⟩

theorem all_iff (f : Frame) (a b c : ℕ) :
    (∀ k, f.returns a b c k) ↔ f.returns a b c 0 ∧ f.paired :=
  ⟨fun h => ⟨h 0,three_pairs (by decide : 0 < 1) (by decide : 1 < 2) (h 0) (h 1) (h 2)⟩,
    fun ⟨hr,hp⟩ _ => (paired_shift hp).mpr hr⟩

end Frame

end
end Burau4.Compass.Match
