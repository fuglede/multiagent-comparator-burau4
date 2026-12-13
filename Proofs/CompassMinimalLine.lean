import Proofs.CompassRunRecover

/-! In a return minimal in both letter counts every run is rigid, simultaneously.
This includes the two boundary runs and proper subruns. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

structure MinimalLine (w : List Bool) : Prop where
  hasQ : false ∈ w
  returns : Carries w true
  shortest : ∀ t : List Bool, false ∈ t → Carries t true → t.count false ≤ w.count false →
    t.count true ≤ w.count true → w.length ≤ t.length

theorem minimalLine_of_not_faithful (hf : ¬ Faithful) : ∃ w, MinimalLine w := by
  rw [faithful_iff_line] at hf
  push Not at hf
  obtain ⟨m,hm⟩ := hf
  have he : ∃ n, ∃ t : List Bool, false ∈ t ∧ Carries t true ∧ t.length = n :=
    ⟨_,_,by simp,hm,rfl⟩
  classical
  obtain ⟨w,hq,hw,hn⟩ := Nat.find_spec he
  refine ⟨w,hq,hw,?_⟩
  intro t ht hr _ _
  rw [hn]
  exact Nat.find_min' he ⟨t,ht,hr,rfl⟩

private theorem q_regular {r : List Bool} (hr : false ∉ r) : size false (rightSide r) ≠ 0 := by
  have hh : r = List.replicate r.length true := by
    refine List.eq_replicate_length.mpr ?_
    intro d hd
    cases d
    · exact (hr hd).elim
    · rfl
  have he : size false (vec true) ≠ 0 := by
    intro hz
    have := congrArg (eval (0 : ℤ)) (size_zero hz 0)
    norm_num [off,axis,vec,disc,qLine,jump,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] at this
  rw [hh,rightSide,vec_pow]
  have hs := (ratio_smul false ((-1 : ℤ[X])^r.length) (vec true)).2
  simp only [fixed,Bool.false_eq_true,ite_false] at hs
  rw [ite_eq_left rfl,hs]
  exact mul_ne_zero (by simp) he

variable {l r : List Bool} {n : ℕ} {d : Bool}

theorem MinimalLine.plane (hw : MinimalLine (run l d n r)) (hn : 0 < n) :
    size d (rightSide r) ≠ 0 := by
  intro hs
  have hh : false ∈ l++r := by
    by_contra he
    have hq := hw.hasQ
    cases d
    · exact q_regular (fun h => he (List.mem_append_right _ h)) hs
    · simp [run,List.mem_replicate] at hq
      exact he (List.mem_append.mpr hq)
  have := hw.shortest _ hh (drop_run hw.returns hs)
    (by simp [run]) (by simp [run])
  simp only [run,List.length_append,List.length_replicate] at this
  omega

theorem MinimalLine.recover (hw : MinimalLine (run l d n r)) (hn : 0 < n) :
    recoverRun l d r = n := recover_run hw.returns (hw.plane hn)

theorem MinimalLine.unique (hw : MinimalLine (run l d n r)) (hn : 0 < n) {k : ℕ}
    (hk : Carries (run l d k r) true) : n = k :=
  (hw.recover hn).symm.trans (recover_run hk (hw.plane hn))


theorem Carries.minimal {w : List Bool} (hr : Carries w true) (hq : false ∈ w) :
    ∃ t, MinimalLine t ∧ t.count false ≤ w.count false ∧ t.count true ≤ w.count true := by
  have he : ∃ n, ∃ t : List Bool, false ∈ t ∧ Carries t true ∧
      t.count false ≤ w.count false ∧ t.count true ≤ w.count true ∧ t.length = n :=
    ⟨_,w,hq,hr,le_rfl,le_rfl,rfl⟩
  classical
  obtain ⟨t,hf,ht,hu,hv,hn⟩ := Nat.find_spec he
  refine ⟨t,⟨hf,ht,?_⟩,hu,hv⟩
  intro r hm hb hx hy
  rw [hn]
  exact Nat.find_min' he ⟨r,hm,hb,hx.trans hu,hy.trans hv,rfl⟩

end
end Burau4.Compass.OpenSlot
