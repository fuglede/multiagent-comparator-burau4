import Proofs.CompassNineTotal

/-! Fix a list of directed runs and lower bounds. Each run may be
extended independently by any nonnegative multiple of six. -/
namespace Burau4.Compass.Nine
noncomputable section

inductive Extends : Runs → Runs → Prop
  | nil : Extends [] []
  | cons {l m} (d : Bool) (n k : ℕ) (h : Extends l m) :
      Extends ((d,n)::l) ((d,n+6*k)::m)

def available (i : I) (d : Bool) : Runs → Prop
  | [] => False
  | p::l => (p.1 = d ∧ finish i (residues l) = point d) ∨ available i d l

variable {l m u : Runs}

theorem Extends.self (l : Runs) : Extends l l := by
  induction l with
  | nil => exact .nil
  | cons p l ih => exact .cons p.1 p.2 0 ih

theorem Extends.trans (h : Extends l m) (g : Extends m u) : Extends l u := by
  induction h generalizing u with
  | nil => exact g
  | cons d n k h ih =>
    cases g with
    | cons _ _ j g =>
      rw [show n + 6*k + 6*j = n + 6*(k+j) by omega]
      exact .cons _ _ _ (ih g)

theorem Extends.fixed (h : Extends l m) : residues m = residues l := by
  induction h with
  | nil => rfl
  | @cons l m d n k h ih =>
    change List.replicate ((n+6*k)%6) d ++ residues m = List.replicate (n%6) d ++ residues l
    rw [ih,show (n+6*k)%6 = n%6 by omega]

theorem Extends.same (h : Extends l m) (i : I) (b : Bool) :
    available i b m ↔ available i b l := by
  induction h with
  | nil => rfl
  | cons d n k h ih => simp only [available,h.fixed,ih]

theorem Extends.direction (h : Extends l m) (i : I) :
    (net i l < net i m → available i false l) ∧
    (net i m < net i l → available i true l) := by
  induction h with
  | nil => simp
  | @cons l m d n k h ih =>
    simp only [net,h.fixed,available,contribution]
    by_cases he : finish i (residues l) = point d
    · cases d <;> simp [he,sign] <;> intro hx
      · exact ih.2 (by omega)
      · exact ih.1 (by omega)
    · simpa only [ite_eq_right he,zero_mul,zero_add] using
        And.intro (fun h => Or.inr (ih.1 h)) (fun h => Or.inr (ih.2 h))

theorem insert_chunk {i : I} {d : Bool} (h : available i d l) (k : ℕ) :
    ∃ m, Extends l m ∧ (writeRuns m).length = (writeRuns l).length + 6*k ∧
      ∀ j, net j m = net j l + (if j = i then sign d * k else 0) := by
  induction l with
  | nil => exact h.elim
  | cons p l ih =>
    rcases h with ⟨hb,he⟩|hh
    · obtain ⟨b,n⟩ := p
      change b = d at hb
      subst b
      refine ⟨_,.cons d n k (.self l),by simp [write_cons]; omega,?_⟩
      intro j
      have ht : finish j (residues l) = point d ↔ j = i := by
        rw [← he]
        exact (exit_bijective _).injective.eq_iff
      simp only [net,contribution,ht]
      split_ifs <;> push_cast <;> cases d <;> simp [sign] <;> omega
    · obtain ⟨m,hm,hl,ht⟩ := ih hh
      refine ⟨_,.cons p.1 p.2 0 hm,by simp [write_cons,hl,add_assoc],?_⟩
      intro j
      simp only [net,hm.fixed,ht,add_assoc,Nat.mul_zero,add_zero]

end
end Burau4.Compass.Nine
