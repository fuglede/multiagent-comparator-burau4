import Proofs.CompassNineDemand

/-! Solve the integer constraints one orbit at a time.
There is no bound on the number of runs or added blocks. -/
namespace Burau4.Compass.Nine
noncomputable section

variable {l m : Runs}

theorem adjust (h : baseTest (residues l)) (g : Extends l m)
    (i j : I) (hj : j = i ∨ j = partner l i)
    (d : Bool) (k : ℕ) (ha : available j d l) :
    ∃ u, Extends m u ∧ (writeRuns u).length = (writeRuns m).length + 6*k ∧ ∀ t,
      demand u t = demand m t -
        if t = i ∨ t = partner l i then unitCost l i * (sign d * k) else 0 := by
  obtain ⟨u,hu,hl,he⟩ := insert_chunk ((g.same _ _).mpr ha) k
  refine ⟨u,hu,hl,?_⟩
  intro t
  have hp : partner m t = partner l t := by rw [partner,g.fixed,partner]
  have hi : partner l t = i ↔ t = partner l i := by
    exact ⟨fun h₁ => by rw [← h₁,involution h],fun h₁ => by rw [h₁,involution h]⟩
  have hv : partner l t = partner l i ↔ t = i :=
    (Function.Involutive.injective (involution h)).eq_iff
  rw [hu.demand_eq,hp,he,he,unitCost]
  rcases hj with rfl|rfl <;> simp only [hi,hv] <;> split_ifs <;> first | omega | grind

def mass (l : Runs) : ℤ := ∑ i : I, |demand l i|

def budget (l : Runs) : ℤ := 6*(writeRuns l).length + mass l

theorem paid {i : I} {k : ℕ} {u : Runs} {d : Bool}
    (hl : (writeRuns u).length = (writeRuns m).length + 6*k)
    (hk : demand m i = unitCost l i * (sign d * k))
    (hb : ∀ t, t = i ∨ t = partner l i → demand m t = demand m i)
    (hf : ∀ t, demand u t = demand m t -
        if t = i ∨ t = partner l i then unitCost l i * (sign d * k) else 0) :
    budget u = budget m := by
  let amount (j t : I) := if t = j then 18*(k : ℤ) else 0
  have he (t : I) : |demand m t| = |demand u t| + amount i t + amount (partner l i) t := by
    by_cases hp : t = i ∨ t = partner l i
    · rw [hf,ite_eq_left hp,hb t hp,hk,sub_self,abs_zero]
      unfold unitCost amount sign
      rcases hp with rfl|rfl <;> cases d <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
        split_ifs <;> first | omega | grind
    · simp [hf,amount,not_or.mp hp]
  have ha (j : I) : ∑ t : I, amount j t = 18*(k : ℤ) := by simp [amount]
  have hs : mass m = mass u + 18*k + 18*k := by
    unfold mass
    rw [Finset.sum_congr rfl (fun t _ => he t),Finset.sum_add_distrib,Finset.sum_add_distrib,ha,ha]
  rw [budget,budget,hl,hs]
  omega

theorem solve_on (h : possible l) (s : Finset I) :
    ∃ m, Extends l m ∧ budget m = budget l ∧ (∀ i ∈ s, demand m i = 0) ∧
      ∀ i, demand m i = 0 ∨ demand m i = demand l i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨l,.self _,rfl,by simp,fun _ => .inr rfl⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm,hml,he,ht⟩ := ih
    by_cases hz : demand m i = 0
    · exact ⟨m,hm,hml,by simpa using And.intro hz he,ht⟩
    have hu := (ht i).resolve_left hz
    obtain ⟨d,k,ha,hk⟩ := amount h (hu ▸ hz : demand l i ≠ 0)
    have hx : ∃ j, (j = i ∨ j = partner l i) ∧ available j d l := by
      rcases ha with ha|ha
      · exact ⟨i,.inl rfl,ha⟩
      · exact ⟨_,.inr rfl,ha⟩
    obtain ⟨j,hj,hj'⟩ := hx
    obtain ⟨u,hg,hul,hf⟩ := adjust h.1 hm i j hj d k hj'
    have hb (t : I) (hp : t = i ∨ t = partner l i) : demand m t = demand m i := by
      rcases hp with rfl|rfl
      · rfl
      · rw [show partner l i = partner m i by rw [partner,partner,hm.fixed]]
        exact same_demand (by rw [hm.fixed]; exact h.1) i
    have hw (t : I) (hp : t = i ∨ t = partner l i) : demand u t = 0 := by
      rw [hf,ite_eq_left hp,hb t hp,hu,hk,sub_self]
    refine ⟨u,hm.trans hg,(paid hul (hu.trans hk) hb hf).trans hml,?_,?_⟩
    · intro t hts
      by_cases hp : t = i ∨ t = partner l i
      · exact hw _ hp
      rw [hf,ite_eq_right hp,sub_zero]
      exact he _ ((Finset.mem_insert.mp hts).resolve_left (fun hh => hp (.inl hh)))
    · intro t
      by_cases hp : t = i ∨ t = partner l i
      · exact .inl (hw _ hp)
      rw [hf,ite_eq_right hp,sub_zero]
      exact ht t

theorem possible_iff (l : Runs) :
    possible l ↔ ∃ m, Extends l m ∧ linearTest m := by
  refine ⟨fun h => ?_,fun ⟨_,g,k⟩ => necessary g k⟩
  obtain ⟨m,hm,_,he,_⟩ := solve_on h Finset.univ
  exact ⟨m,hm,by rw [hm.fixed]; exact h.1,
    fun i => (sub_eq_zero.mp (he i (Finset.mem_univ _))).symm⟩

end
end Burau4.Compass.Nine
