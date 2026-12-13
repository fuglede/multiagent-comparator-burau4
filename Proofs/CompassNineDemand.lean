import Proofs.CompassNineExtend

/-! A pair of states interchanged by the core has a common demand.
A fixed state counts both copies of the same run. -/
namespace Burau4.Compass.Nine
noncomputable section

def partner (l : Runs) (i : I) := finish i (residues l)
def demand (l : Runs) (i : I) := target i (residues l) - 18*paired i l
def unitCost (l : Runs) (i : I) : ℤ := if partner l i = i then 36 else 18
def usable (l : Runs) (i : I) (d : Bool) :=
  available i d l ∨ available (partner l i) d l

def possible (l : Runs) :=
  baseTest (residues l) ∧ ∀ i,
    unitCost l i ∣ demand l i ∧
    (0 < demand l i → usable l i false) ∧
    (demand l i < 0 → usable l i true)

variable {l m : Runs}

theorem involution (h : baseTest (residues l)) (i : I) :
    partner l (partner l i) = i := (h i).1

theorem same_demand (h : baseTest (residues l)) (i : I) :
    demand l (partner l i) = demand l i := by
  simp only [demand,target,partner,paired,weight_append,(h _).1]
  ring

theorem Extends.demand_eq (h : Extends l m) (i : I) :
    demand m i = demand l i - 18*((net i m - net i l) +
      (net (partner l i) m - net (partner l i) l)) := by
  simp only [demand,paired,partner,h.fixed]
  ring

theorem necessary (h : Extends l m) (ht : linearTest m) : possible l := by
  have hb : baseTest (residues l) := h.fixed ▸ ht.1
  refine ⟨hb,?_⟩
  intro i
  have he : demand m i = 0 := sub_eq_zero.mpr (ht.2 i).symm
  rw [h.demand_eq] at he
  refine ⟨?_,?_,?_⟩
  · rw [unitCost]
    split_ifs with hs
    · rw [hs] at he
      omega
    · omega
  · intro hn
    by_cases hi : net i l < net i m
    · exact .inl ((h.direction i).1 hi)
    · exact .inr ((h.direction _).1 (by omega))
  · intro hn
    by_cases hi : net i m < net i l
    · exact .inl ((h.direction i).2 hi)
    · exact .inr ((h.direction _).2 (by omega))

theorem amount {i : I} (h : possible l) (hn : demand l i ≠ 0) :
    ∃ d k, usable l i d ∧ demand l i = unitCost l i * (sign d * (k : ℕ)) := by
  obtain ⟨k,hk⟩ := (h.2 i).1
  have hu : 0 < unitCost l i := by unfold unitCost; split <;> decide
  rcases lt_or_gt_of_ne hn with hs|hs
  · refine ⟨true,(-k).toNat,(h.2 i).2.2 hs,?_⟩
    have hm : k < 0 := neg_of_mul_neg_right (hk ▸ hs) hu.le
    rw [Int.toNat_of_nonneg (by omega),hk]
    simp [sign]
  · refine ⟨false,k.toNat,(h.2 i).2.1 hs,?_⟩
    have hm : 0 < k := pos_of_mul_pos_right (hk ▸ hs) hu.le
    rw [Int.toNat_of_nonneg hm.le,hk]
    simp [sign]

end
end Burau4.Compass.Nine
