import Proofs.CompassNineLengths

/-! The feasible lengths form the empty set, a singleton, or a full
progression of step twelve. This classifies the joint jet tests only. -/
namespace Burau4.Compass.Nine
noncomputable section

variable {l m : Runs}

theorem extend_both (h : Extends l m) (ht : linearTest m) (hx : mixed l) (k : ℕ) :
    ∃ u, Extends l u ∧ linearTest u ∧ (writeRuns u).length = (writeRuns m).length + 12*k := by
  obtain ⟨i,hp,hq⟩ := hx
  have hb := (necessary h ht).1
  have he (d : Bool) (ha : usable l i d) :
      ∃ j, (j = i ∨ j = partner l i) ∧ available j d l := by
    rcases ha with hh|hh
    · exact ⟨_,.inl rfl,hh⟩
    · exact ⟨_,.inr rfl,hh⟩
  obtain ⟨p,hp',ha⟩ := he _ hp
  obtain ⟨q,hq',hc⟩ := he _ hq
  obtain ⟨v,hv,hl,hf⟩ := adjust hb h i p hp' _ k ha
  obtain ⟨u,hu,hn,hg⟩ := adjust hb (h.trans hv) i q hq' _ k hc
  have hh := h.trans (hv.trans hu)
  refine ⟨u,hh,⟨by rw [hh.fixed]; exact hb,?_⟩,by omega⟩
  intro t
  have hz : demand m t = 0 := sub_eq_zero.mpr (ht.2 t).symm
  have hd : demand u t = 0 := by
    rw [hg,hf,hz]
    split <;> simp [sign]
  exact (sub_eq_zero.mp hd).symm

def joint (w : List Bool) :=
  Closed w ∧ moment w = (high w : ℤ)+1 ∧ scalarJet (w++w) (high w*2)

def minimum (l : Runs) := (budget l).toNat / 6

theorem lengths_iff (l : Runs) (n : ℕ) :
    (∃ m, Extends l m ∧ joint (writeRuns m) ∧ (writeRuns m).length = n) ↔
    possible l ∧ ∃ k : ℕ, n = minimum l + 12*k ∧ (0 < k → mixed l) := by
  constructor
  · rintro ⟨m,hm,ht,rfl⟩
    have hu := (joint_iff m).mpr ht
    obtain ⟨k,hk,hx⟩ := excess_length hm hu
    have hp := necessary hm hu
    obtain ⟨u,_,_,hb⟩ := solved_min hp
    exact ⟨hp,k,by unfold minimum; omega,hx⟩
  · rintro ⟨hp,k,rfl,hk⟩
    obtain ⟨m,hm,ht,hl⟩ := solved_min hp
    have he : (writeRuns m).length = minimum l := by unfold minimum; omega
    by_cases hz : 0 < k
    · obtain ⟨u,hu,hv,hn⟩ := extend_both hm ht (hk hz) k
      exact ⟨u,hu,(joint_iff u).mp hv,by omega⟩
    · exact ⟨m,hm,(joint_iff m).mp ht,by omega⟩

end
end Burau4.Compass.Nine
