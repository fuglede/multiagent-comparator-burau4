import Proofs.CompassNineSolve

/-! A choice of sign per state prices every added block at plus
or minus six. A block with the opposite sign adds twelve to the excess. -/
namespace Burau4.Compass.Nine
noncomputable section

def bill (c : I → ℤ) (l : Runs) := ∑ i : I, c i * net i l

def wrong (c : I → ℤ) (l : Runs) := ∃ i d, available i d l ∧ c i ≠ sign d

variable {l m : Runs}

theorem bill_cons (c : I → ℤ) (d : Bool) (n : ℕ) (l : Runs) {i : I}
    (hi : finish i (residues l) = point d) :
    bill c ((d,n)::l) = c i * (sign d * (n/6 : ℕ)) + bill c l := by
  have he (j : I) : finish j (residues l) = point d ↔ j = i := by
    rw [← hi]
    exact (exit_bijective _).injective.eq_iff
  simp only [bill,net,mul_add,Finset.sum_add_distrib,contribution,he,ite_mul,zero_mul,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem Extends.price (h : Extends l m) (c : I → ℤ) (hc : ∀ i, c i = 1 ∨ c i = -1) :
    ∃ k : ℕ, ((writeRuns m).length : ℤ) = (writeRuns l).length +
      6*(bill c m - bill c l) + 12*k ∧ (0 < k → wrong c l) := by
  induction h with
  | nil => exact ⟨0,by simp,by simp⟩
  | @cons l m d n j h ih =>
    obtain ⟨k,hk,hw⟩ := ih
    obtain ⟨i,hi⟩ := (exit_bijective (residues l)).surjective (point d)
    change finish i (residues l) = point d at hi
    have hu : 0 < k → wrong c ((d,n)::l) := by
      intro hp
      obtain ⟨t,e,ha,hne⟩ := hw hp
      exact ⟨t,e,.inr ha,hne⟩
    rw [bill_cons c d n l hi,bill_cons c d _ m (i := i) (by rw [h.fixed,hi])]
    simp only [write_cons,List.length_append,List.length_replicate,Nat.cast_add]
    by_cases hh : c i = sign d
    · refine ⟨k,?_,hu⟩
      cases d <;> simp [hh,sign] <;> omega
    · refine ⟨k+j,?_,fun _ => ⟨i,d,.inl ⟨rfl,hi⟩,hh⟩⟩
      rcases hc i with hs|hs <;> cases d <;> simp [sign,hs] at hh ⊢ <;> omega

theorem solved_min {l : Runs} (h : possible l) :
    ∃ m, Extends l m ∧ linearTest m ∧ 6*((writeRuns m).length : ℤ) = budget l := by
  obtain ⟨m,hm,hb,he,_⟩ := solve_on h Finset.univ
  have hu (i : I) := he i (Finset.mem_univ i)
  refine ⟨m,hm,⟨by rw [hm.fixed]; exact h.1,fun i => (sub_eq_zero.mp (hu i)).symm⟩,?_⟩
  simpa [budget,mass,hu] using hb

end
end Burau4.Compass.Nine
