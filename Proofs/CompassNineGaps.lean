import Proofs.CompassNineExample

/-! A leading term test before choosing any of the run lengths.
Group the slots into positive P,Q pairs. -/
namespace Burau4.Compass.Nine
noncomputable section

def clean : Runs → Prop
  | [] => True
  | (true,n)::(false,m)::l => 0 < n ∧ 0 < m ∧ m%3 ≠ 2 ∧ clean l
  | _ => False

variable {l m : Runs}

theorem clean_extension (h : Extends l m) (hc : clean l) : clean m := by
  induction l using List.twoStepInduction generalizing m with
  | nil => cases h; trivial
  | singleton p => obtain ⟨d,n⟩ := p; cases d <;> contradiction
  | cons_cons p q l ih _ =>
    cases h with
    | cons d n k h =>
      cases h with
      | cons b t j h =>
        cases d <;> cases b <;> simp only [clean] at hc
        exact ⟨by omega,by omega,by omega,ih h hc.2.2.2⟩

theorem clean_spells (h : clean l) :
    ∃ b, writeRuns l = spells b ∧ ∀ n ∈ b, n%3 ≠ 2 := by
  induction l using List.twoStepInduction with
  | nil => exact ⟨[],rfl,by simp⟩
  | singleton p => cases p; simp [clean] at h
  | cons_cons p q l ih _ =>
    obtain ⟨d,n⟩ := p
    obtain ⟨b,t⟩ := q
    cases d <;> cases b <;> simp only [clean] at h
    obtain ⟨u,hu,ht⟩ := ih h.2.2.2
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
    refine ⟨List.replicate n 0 ++ t::u,?_,?_⟩
    · have he (k : ℕ) : spells (List.replicate k 0 ++ t::u) =
          List.replicate k true ++ spells (t::u) := by
        induction k with
        | zero => rfl
        | succ k ih => exact congrArg (true :: ·) ih
      rw [write_cons,write_cons,hu,he,List.replicate_succ',List.append_assoc]
      rfl
    · intro a ha
      simp only [List.mem_append,List.mem_replicate,List.mem_cons] at ha
      rcases ha with ⟨_,rfl⟩|rfl|ha
      · decide
      · exact h.2.2.1
      · exact ht _ ha


theorem excludes (hc : clean l) (h : Extends l m) : ¬ Square (writeRuns m) := by
  obtain ⟨b,he,hb⟩ := clean_spells (clean_extension h hc)
  rw [he]
  intro hs
  apply unsafe_double hs (fun _ hn => hb _ (List.mem_of_mem_head? hn))
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro n t r s hr
  have hu : n ∈ b ++ b ∧ t ∈ b ++ b := by rw [hr]; simp
  simp only [List.mem_append,or_self] at hu
  exact ⟨fun h => (hb _ hu.2 h).elim,fun h => (hb _ hu.1 h).elim⟩

end
end Burau4.Compass.Nine
