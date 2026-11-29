module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Function

public section

/-! Products of permutations that preserve a region and miss a point of it. -/

namespace Burau4.ExteriorConeInclusion

variable {α : Type*} {region : Set α}

theorem prod_mapsTo (steps : List (Equiv.Perm α))
    (h : ∀ f ∈ steps, Set.MapsTo f region region) :
    Set.MapsTo steps.prod region region := by
  induction steps with
  | nil => simpa only [List.prod_nil, Equiv.Perm.coe_one] using Set.mapsTo_id region
  | cons g steps ih =>
    intro x hx
    rw [List.prod_cons, Equiv.Perm.mul_apply]
    exact h g (by simp) (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) hx)

/-- A core that takes an outside point inside gives a missed point after padding. -/
theorem padded_core_misses {left core right : Equiv.Perm α}
    (hl : Set.MapsTo left region region) (hr : Set.MapsTo right region region)
    {x : α} (hx : x ∉ region) (hc : core x ∈ region) :
    ∃ y ∈ region, y ∉ (left * core * right) '' region := by
  refine ⟨left (core x), hl hc, ?_⟩
  rintro ⟨z, hz, he⟩
  have hright : right z = x :=
    core.injective (left.injective (by simpa only [Equiv.Perm.mul_apply] using he))
  exact hx (hright ▸ hr hz)

theorem prod_misses (steps : List (Equiv.Perm α))
    (h : ∀ g ∈ steps, Set.MapsTo g region region)
    {f : Equiv.Perm α} (hf : f ∈ steps)
    {z : α} (hz : z ∈ region) (hm : z ∉ f '' region) :
    ∃ y ∈ region, y ∉ steps.prod '' region := by
  induction steps with
  | nil => simp at hf
  | cons g steps ih =>
    have ht : ∀ a ∈ steps, Set.MapsTo a region region := fun a ha =>
      h a (List.mem_cons_of_mem _ ha)
    rw [List.mem_cons] at hf
    rcases hf with rfl | hf
    · refine ⟨z, hz, ?_⟩
      rintro ⟨x, hx, he⟩
      exact hm ⟨steps.prod x, prod_mapsTo steps ht hx,
        by simpa only [List.prod_cons, Equiv.Perm.mul_apply] using he⟩
    · obtain ⟨y, hy, hmiss⟩ := ih ht hf
      refine ⟨g y, h g (by simp) hy, ?_⟩
      rintro ⟨x, hx, he⟩
      exact hmiss ⟨x, hx, g.injective
        (by simpa only [List.prod_cons, Equiv.Perm.mul_apply] using he)⟩

theorem prod_ne_one_of_misses (steps : List (Equiv.Perm α))
    (h : ∀ g ∈ steps, Set.MapsTo g region region)
    {f : Equiv.Perm α} (hf : f ∈ steps)
    {z : α} (hz : z ∈ region) (hm : z ∉ f '' region) :
    steps.prod ≠ 1 := by
  obtain ⟨y, hy, hmiss⟩ := prod_misses steps h hf hz hm
  intro he
  exact hmiss ⟨y, hy, by rw [he]; rfl⟩

end Burau4.ExteriorConeInclusion
