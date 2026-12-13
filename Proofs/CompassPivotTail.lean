import Proofs.CompassPivotImbalance

/-! In the reflection model an exchange represents the initial reflection itself. Removing it leaves a reduced word in the kernel. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open ReflectionWords TurnCollection

theorem seam_frame : frame none * liftP seam = u • ((reflection none).val * frame none) := by
  have he : liftP seam = !![-u,-u-1,-u-u^2;0,u,0;0,0,u] := by
    change seam.map incl = _
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [seam,incl_X]
  have hs : NormalizedReflectionFrame.swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  rw [he]
  simp [frame,hs]
  (repeat' apply And.intro) <;> first | ring1 | linear_combination uz | linear_combination -uz

variable {w : List Bool}

theorem near.initial (h : near w) (he : exchange w) :
    ReflectionWords.eval (route none w) = reflection none := by
  obtain ⟨hc,_,_,ht⟩ := h.data
  have hh := transfer none w
  rw [(closed_iff _ _).mp hc,← high_eq _ hc,ht,h.seam_of_exchange he,liftP_power,
    mul_smul_comm,seam_frame,← mul_smul,← pow_succ] at hh
  have hm := smul_right_injective M (pow_ne_zero _ (left_ne_zero_of_mul_eq_one uz)) hh
  have hz := congrArg (fun Z => Z * (frame none).adjugate) hm
  simp only [mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_one] at hz
  exact Units.ext (smul_right_injective M (frame_det _) hz)

theorem near.tail (h : near w) (he : exchange w) :
    ReflectionWords.eval (route none w).tail = 1 := by
  have ht := h.initial he
  have hn : w ≠ [] := by rintro rfl; simp [near] at h
  obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hh (i : Color) (L : List Color) : ReflectionWords.eval (i::L) =
      reflection i * ReflectionWords.eval L := rfl
  rw [route,hh] at ht
  rw [route,List.tail_cons,← mul_right_inj (reflection none),ht,mul_one]

theorem near.minimum (h : near w) (he : exchange w) :
    20 ≤ w.count false ∧ ∀ i, 14 ≤ (route none w).tail.count i := by
  have ht := h.tail he
  have hr := (List.isChain_append.mp (route_chain none w)).1.tail
  have hd := h.data.2.2.1
  have hl : (route none w).tail.length = 2*w.count false + 2 := by
    rw [List.length_tail,route_length,hd]; omega
  have hn : (route none w).tail ≠ [] := by intro e; rw [e,List.length_nil] at hl; omega
  exact ⟨by have := reflection_length _ hr hn ht; omega,reflection_count _ hr hn ht⟩

end
end Burau4.Compass.Pivot
