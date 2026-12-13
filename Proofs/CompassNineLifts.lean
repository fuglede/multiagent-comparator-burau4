import Proofs.CompassNineMix

/-! Positive solutions to the linear tests always have a mixed orbit.
Thus only the empty word can be isolated among the feasible lengths. -/
namespace Burau4.Compass.Nine
noncomputable section

theorem point_fixed (d : Bool) (i : I) (n : ℕ) :
    finish i (List.replicate n d) = point d ↔ i = point d := by
  have hh := run_point i d n
  unfold contribution at hh
  have hn : sign d ≠ 0 := by cases d <;> decide
  split_ifs at hh <;> simp_all

theorem tally_run (b d : Bool) (i : I) (n : ℕ) :
    tally i d (List.replicate n b) = if b = d ∧ i = point d then n else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.replicate_succ,tally,ih]
    by_cases h : b = d
    · subst b
      simp only [point_fixed]
      split_ifs <;> omega
    · simp [h]

variable {l m : Runs} {d : Bool} {i : I}

theorem available_of_tally (h : 0 < tally i d (writeRuns l)) : available i d l := by
  induction l with
  | nil => simp [writeRuns,tally] at h
  | cons p l ih =>
    rw [write_cons,tally_append,tally_run,(decompose _ _).1] at h
    split at h
    · exact .inl ‹_›
    · exact .inr (ih (by omega))

theorem usable_of_tally (h : 0 < tally i d (writeRuns l ++ writeRuns l)) : usable l i d := by
  rw [tally_append,(decompose _ _).1] at h
  rcases Nat.add_pos_iff_pos_or_pos.mp h with hh|hh
  · exact .inr (available_of_tally hh)
  · exact .inl (available_of_tally hh)

theorem mixed_of_linear (ht : linearTest l) (hn : 0 < (writeRuns l).length) : mixed l := by
  have hr := regular_of_joint (w := writeRuns l) ((joint_iff l).mp ht)
  obtain ⟨i,hp,hq⟩ := common_point hr (by rw [List.length_append]; omega)
  exact ⟨i,usable_of_tally hp,usable_of_tally hq⟩

theorem Extends.pull (h : Extends l m) (hm : mixed m) : mixed l := by
  obtain ⟨i,hp,hq⟩ := hm
  refine ⟨i,?_⟩
  simpa only [usable,partner,h.fixed,h.same] using And.intro hp hq

theorem spectrum (l : Runs) (n : ℕ) (hn : 0 < n) :
    (∃ m, Extends l m ∧ joint (writeRuns m) ∧ (writeRuns m).length = n) ↔
    possible l ∧ mixed l ∧ ∃ k : ℕ, n = minimum l + 12*k := by
  constructor
  · rintro ⟨m,hm,ht,rfl⟩
    obtain ⟨hp,k,hk,_⟩ := (lengths_iff l _).mp ⟨m,hm,ht,rfl⟩
    exact ⟨hp,hm.pull (mixed_of_linear ((joint_iff m).mpr ht) hn),k,hk⟩
  · rintro ⟨hp,hx,k,hk⟩
    exact (lengths_iff l _).mpr ⟨hp,k,hk,fun _ => hx⟩

end
end Burau4.Compass.Nine
