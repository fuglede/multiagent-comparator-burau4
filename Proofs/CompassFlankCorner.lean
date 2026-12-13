import Proofs.CompassFlankSurvive

/-! The two Laurent corners of the nearest outside generator have the same second ratio. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def corner (k : ℤ) : R := P*P*(T k - 1) + 1
def bottom (k : ℤ) : R := T k * corner (-k)
def jump (k : ℤ) : R := P*C' 0*(1 - T k)

def ratio (k : ℤ) := if k=1 ∨ k= -1 then (1:ℤ) else 2
theorem ratio_neg (k : ℤ) : ratio (-k) = ratio k := by unfold ratio; split_ifs <;> omega

theorem corner_top {k : ℤ} (h : k≠0) :
    ∃ a : ℤ, Top (corner k) (2+max k 0) a (ratio k) := by
  have ht : Top (1:R) 0 1 0 := by simpa using top_T 0
  have hp := reflection.2.2.2.mul reflection.2.2.2
  rw [corner,sub_eq_add_neg]
  rcases lt_or_gt_of_ne h with e|e
  · have u := ht.neg.add_lower (top_T k) e (-1) (by decide)
    rw [add_comm (-1:R)] at u
    have t := (hp.mul u).add_lower ht (by decide) (-1) (by decide)
    refine ⟨-1,?_⟩
    unfold ratio
    convert t using 1 <;> (try split_ifs) <;> omega
  · have u := (top_T k).add_lower ht.neg e (-1) (by decide)
    have t := (hp.mul u).add_lower ht (by omega) 1 (by decide)
    refine ⟨1,?_⟩
    unfold ratio
    convert t using 1 <;> (try split_ifs) <;> omega

theorem corner_bar (k : ℤ) : invert (corner k) = corner (-k) := by
  simp only [corner,map_add,map_mul,map_sub,map_one,bar_P,invert_T]

theorem bottom_bar (k : ℤ) : invert (bottom k) = bottom (-k) := by
  rw [bottom,bottom,map_mul,corner_bar,invert_T]

theorem jump_ne {k : ℤ} (h : k≠0) : jump k ≠ 0 := by
  have p := ends_reflection
  have e := ends_one.add (ends_T k).neg (by omega) (by omega)
  rw [jump,sub_eq_add_neg]
  exact (measure ((p.2.2.2.mul p.2.2.1).mul e)).2.2.1

theorem jump_neg (k : ℤ) : T k * jump (-k) = -jump k := by
  rw [jump,jump,mul_left_comm,mul_sub,mul_one,← T_add,add_neg_cancel,T_zero]
  ring

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
