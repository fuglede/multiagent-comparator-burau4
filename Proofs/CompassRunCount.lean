import Proofs.CompassTemplate

/-! Pass from arbitrary templates to actual runs counted by
direction changes. A closed square can be cut at a Q to P change. -/
namespace Burau4.Compass
noncomputable section

theorem encode_runs (d : Bool) (w : List Bool) :
    ∃ n l, writeRuns ((d,n+1)::l) = d::w ∧ l.length = follows d w := by
  induction w generalizing d with
  | nil => exact ⟨0,[],rfl,rfl⟩
  | cons e w ih =>
    obtain ⟨n,l,he,hl⟩ := ih e
    by_cases h : d = e
    · subst d
      refine ⟨n+1,l,congrArg (e :: ·) he,?_⟩
      simp [follows,hl]
    · refine ⟨0,(e,n+1)::l,congrArg (d :: ·) he,?_⟩
      rw [List.length_cons,hl,follows,show (d != e).toNat = 1 by
        cases d <;> cases e <;> first | rfl | contradiction,add_comm]

theorem Square.cyclic_runs {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) :
    ∃ l : Runs, w ~r writeRuns l ∧ l.length = changes w := by
  obtain ⟨r,hr⟩ := h.defect.singleton (odd_length h ho)
  let a := (false::r) ++ [false]
  have he : w ~r true::a := hr.trans List.IsRotated.cons_append_singleton
  obtain ⟨n,l,hw,hl⟩ := encode_runs true a
  refine ⟨(true,n+1)::l,by rw [hw]; exact he,?_⟩
  rw [List.length_cons,hl,changes_rotate he,changes,
    show (true::a).getLast? = some false from by
      change ((true::false::r) ++ [false]).getLast? = _
      rw [List.getLast?_append]; rfl,follows,add_comm]
  rfl

theorem write_length {l : Runs} {M : ℕ} (h : ∀ p ∈ l, p.2 < M) :
    (writeRuns l).length ≤ l.length * M := by
  induction l with
  | nil => simp [writeRuns]
  | cons p l ih =>
    have := ih (fun q hq => h q (by simp [hq]))
    have := h p (by simp)
    rw [write_cons,List.length_append,List.length_replicate,List.length_cons,Nat.succ_mul]
    omega

theorem Shortest.by_changes {w : List Bool} (hm : Shortest w)
    (h : Square w) (ho : w.length % 2 = 1) :
    w.length ≤ changes w * runBound (changes w) := by
  obtain ⟨l,hr,hl⟩ := h.cyclic_runs ho
  have he := hr.perm.length_eq
  have ht : Shortest (writeRuns l) := fun r hs hi => by rw [← he]; exact hm _ hs hi
  rw [he,← hl]
  exact write_length (ht.runs (h.rotate hr) (he ▸ ho))

theorem ShortestCorner.by_changes {w : List Bool} (hm : ShortestCorner w)
    (h : pencil w 0 0 = 0) :
    w.length ≤ (internalChanges w + 1) * runBound (internalChanges w + 1) := by
  cases w with
  | nil => simp
  | cons d w =>
    obtain ⟨n,l,he,hl⟩ := encode_runs d w
    have hu := write_length ((show ShortestCorner (writeRuns ((d,n+1)::l)) by
      rwa [he]).runs (by rwa [he]))
    simpa only [he,List.length_cons,hl,internalChanges] using hu

end
end Burau4.Compass
