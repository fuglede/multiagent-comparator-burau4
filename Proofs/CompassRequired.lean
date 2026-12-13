import Proofs.CompassStrata

/-! The plane obstruction forces a run of each letter of length
two modulo three. We need the run on the original cycle. -/
namespace Burau4.Compass
noncomputable section

private theorem required_in {k : List ℕ} (h : Square (spells k)) :
    ∃ n ∈ k, n % 3 = 2 := by
  by_contra! hnone
  apply unsafe_double h (fun n hn => hnone n (List.mem_of_mem_head? hn))
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b l r he
  have ha : a ∈ k ++ k := by rw [he]; simp
  have hb : b ∈ k ++ k := by rw [he]; simp
  exact ⟨fun h => (hnone b (by simpa using hb) h).elim,
    fun h => (hnone a (by simpa using ha) h).elim⟩

theorem Square.required_q {l : List Bool} (h : Square l) (hc : 2 ≤ l.count true) :
    ∃ n r, n % 3 = 2 ∧ l ~r (true :: (List.replicate n false ++ true :: r)) := by
  have ht := List.count_pos_iff.mp (show 0 < l.count true by omega)
  obtain ⟨a,b,rfl⟩ := List.append_of_mem ht
  obtain ⟨k,hk⟩ := blocks_of_head (b++a)
  have he : a ++ true::b ~r spells k := by rw [hk]; exact List.isRotated_append
  obtain ⟨n,hn,hm⟩ := required_in (h.rotate he)
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hn
  have hr : a ++ true::b ~r spells (n::(v++u)) := by
    refine he.trans ?_
    change spells (u ++ n::v) ~r spells ((n::v) ++ u)
    simp only [spells,List.flatMap_append]
    exact List.isRotated_append
  have hh := hr.perm.count_eq true
  generalize v++u = t at hh hr
  cases t with
  | nil =>
    rw [hh] at hc
    simp [spells,block,List.count_replicate] at hc
  | cons m t =>
    exact ⟨n,List.replicate m false ++ spells t,hm,by simpa [spells,block] using hr⟩

def gapWord (n : ℕ) (r : List Bool) := false :: (List.replicate n true ++ false :: r)

theorem Square.required_p {l : List Bool} (h : Square l) (hc : 2 ≤ l.count false) :
    ∃ n r, n % 3 = 2 ∧ l ~r gapWord n r := by
  obtain ⟨n,r,hn,hr⟩ := h.flip_dir.required_q (by rwa [(flip_counts _).2])
  refine ⟨n,flip r,hn,?_⟩
  simpa [flip,Function.comp_def,gapWord] using hr.map (!·)

end
end Burau4.Compass
