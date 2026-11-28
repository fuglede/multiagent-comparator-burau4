import Proofs.SecondJetCollection

namespace Burau4.SecondJet

open scoped commutatorElement
open FirstJet (F layer)
open Subgroup

private abbrev Q₆ := F ⧸ layer 5
private abbrev q₆ := QuotientGroup.mk' (layer 5)

/-- The six basic weight-five commutators, with the two repeated mixed
brackets omitted. -/
def basisFive : Fin 6 → F := ![
  wordFive ((false, false), false),
  wordFive ((false, false), true),
  wordFive ((false, true), false),
  wordFive ((false, true), true),
  wordFive ((true, true), false),
  wordFive ((true, true), true)]

theorem basisFive_mem (i : Fin 6) : basisFive i ∈ layer 4 := by
  fin_cases i <;>
    rw [generate_five] <;>
    exact subset_normalClosure (Set.mem_range_self _)

private theorem mixed_mod_sixth (s : Bool) :
    q₆ (wordFive ((true,false),s)) = q₆ (wordFive ((false,true),s)) := by
  let X := wordFour (true,false)
  let Y := wordFour (false,true)
  let r := Y⁻¹ * X
  have hr : r ∈ layer 4 := by
    apply (QuotientGroup.eq_one_iff r).mp
    change (QuotientGroup.mk' (layer 4)) (Y⁻¹ * X) = 1
    rw [map_mul, map_inv, show (QuotientGroup.mk' (layer 4)) X =
      (QuotientGroup.mk' (layer 4)) Y from wordFour_mixed_mod_fifth, inv_mul_cancel]
  have hcent : q₆ r ∈ center Q₆ := FirstJet.central_mod_next hr
  have hxy : q₆ X = q₆ Y * q₆ r := by simp [r]
  simp only [wordFive, map_commutatorElement]
  change ⁅q₆ X,q₆ (FreeGroup.of s)⁆ = ⁅q₆ Y,q₆ (FreeGroup.of s)⁆
  rw [hxy]
  have hc : ⁅q₆ r,q₆ (FreeGroup.of s)⁆ = 1 :=
    (show Commute (q₆ r) (q₆ (FreeGroup.of s)) from
      (mem_center_iff.mp hcent _).symm).commutator_eq
  rw [commutatorElement_mul_left_eq_conj_mul, hc]
  simp

private theorem basisFive_rep (z : (Bool × Bool) × Bool) :
    ∃ i, q₆ (wordFive z) = q₆ (basisFive i) := by
  obtain ⟨⟨j,k⟩,s⟩ := z
  cases j <;> cases k <;> cases s
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨2,mixed_mod_sixth false⟩
  · exact ⟨3,mixed_mod_sixth true⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩

/-- Multiply the weight-five generators in the fixed basis order. -/
def wordFiveProduct (k : Fin 6 → ℤ) : F :=
  (List.ofFn fun i => basisFive i ^ k i).prod

private def combineFive {G : Type*} [CommGroup G] (v : Fin 6 → G) :
    Multiplicative (Fin 6 → ℤ) →* G where
  toFun k := ∏ i, v i ^ k.toAdd i
  map_one' := by simp
  map_mul' p q := by
    change (∏ i, v i ^ (p.toAdd i + q.toAdd i)) =
      (∏ i, v i ^ p.toAdd i) * (∏ i, v i ^ q.toAdd i)
    simp only [zpow_add, Finset.prod_mul_distrib]

/-- Every weight-five word is a product of the six basic powers and a
word in the sixth lower central subgroup. -/
theorem collect_five {w : F} (hw : w ∈ layer 4) :
    ∃ (k : Fin 6 → ℤ) (z : F), z ∈ layer 5 ∧ w = wordFiveProduct k * z := by
  classical
  let : CommGroup (center Q₆) := { (inferInstance : Group (center Q₆)) with
    mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.2 x) }
  let v (i : Fin 6) : center Q₆ :=
    ⟨q₆ (basisFive i), FirstJet.central_mod_next (basisFive_mem i)⟩
  let f := (center Q₆).subtype.comp (combineFive v)
  have rep : layer 4 ≤ f.range.comap q₆ := by
    apply layer_le _ generate_five
    · intro z
      obtain ⟨i,hi⟩ := basisFive_rep z
      let k : Fin 6 → ℤ := Pi.single i 1
      refine ⟨Multiplicative.ofAdd k, ?_⟩
      have hprod : (∏ j, v j ^ k j) = v i := by
        rw [Finset.prod_eq_single i]
        · simp [k]
        · intro j hj hne
          simp [k, Pi.single_eq_of_ne hne]
        · exact fun h => (h (Finset.mem_univ i)).elim
      exact (congrArg Subtype.val hprod).trans hi.symm
    · intro s hs
      change q₆ s ∈ f.range
      rw [show q₆ s = 1 from (QuotientGroup.eq_one_iff s).mpr hs]
      exact one_mem _
  obtain ⟨k,hk⟩ := rep hw
  have hs : q₆ (wordFiveProduct k.toAdd) = f k := by
    simp [wordFiveProduct, f, combineFive, v, Fin.prod_univ_succ]
  have eqn := hs.trans hk
  refine ⟨k.toAdd,(wordFiveProduct k.toAdd)⁻¹ * w,?_,by simp⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change q₆ ((wordFiveProduct k.toAdd)⁻¹ * w) = 1
  rw [map_mul, map_inv, eqn, inv_mul_cancel]

end Burau4.SecondJet
