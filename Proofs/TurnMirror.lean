import Proofs.TurnSteps

/-! Inverting the Laurent variable sends each atom with index k
to the atom with index 1-k. This interchanges signs of the endpoint
comparisons without changing the order of the segments. -/
namespace Burau4.TurnCollection.Interior
open LaurentPolynomial TurnDegrees NormalizedReflectionFrame

def flipIndex (i : ℤ) := 1-i
def mirror (a : List ℤ) := a.map flipIndex

noncomputable section

private def bar : Mˣ →* Mˣ := Units.map (invert (R := ℤ)).toRingHom.mapMatrix.toMonoidHom

private theorem bar_A : bar A = A⁻¹ := by
  apply Units.ext
  change A.val.map invert = A⁻¹.val
  rw [A,folded,FreeGroup.lift_apply_of]
  change (Matrix.diagonal ![-T (-1),-t,1]).map invert = Matrix.diagonal ![-t,-T (-1),1]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [t]

private theorem bar_swap : bar swap = swap := by
  apply Units.ext
  change (!![0,1,0;1,0,0;0,0,1] : M).map invert = !![0,1,0;1,0,0;0,0,1]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp

private theorem bar_E : bar E = A * E * A⁻¹ := by
  have ha : A.val = Matrix.diagonal ![-T (-1),-t,1] := by
    rw [A,folded,FreeGroup.lift_apply_of]
    rfl
  have hb : A⁻¹.val = Matrix.diagonal ![-t,-T (-1),1] := by
    rw [A,folded,FreeGroup.lift_apply_of]
    rfl
  have hs : invert LaurentNorm.s = LaurentNorm.s := by simp [LaurentNorm.s,add_comm]
  have hu : t * T (-1) = 1 := by rw [t,← T_add]; exact T_zero
  have ht : invert t = T (-1) := by simp [t]
  have hv : invert (T (-1) : R) = t := by simp [t]
  apply Units.ext
  change E.val.map invert = _
  rw [Units.val_mul,Units.val_mul,ha,hb,E_val]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [hs,ht,hv,Matrix.mul_apply,Fin.sum_univ_three] <;>
    first | linear_combination -hu | linear_combination -(LaurentNorm.s-1)*hu |
      linear_combination -LaurentNorm.s*hu

private theorem bar_atom (i : ℤ) : bar (atom i) = atom (flipIndex i) := by
  have hu : A⁻¹*A^i = A^(-(1-i)) := by
    rw [← zpow_neg_one,← zpow_add,show -1+i= -(1-i) by omega]
  rw [atom,atom,map_mul,map_mul,map_zpow,map_zpow,bar_A,bar_E,inv_zpow,inv_zpow,
    ← zpow_neg,← zpow_neg _ (-i),neg_neg,← mul_assoc,← mul_assoc,← zpow_add_one,
    mul_assoc _ A⁻¹,hu,flipIndex,show -i+1=1-i by omega]

theorem mirror_path (l : List (List ℤ)) (he : matrixPath l = 1) :
    matrixPath (l.map mirror) = 1 := by
  have hh := congrArg bar he
  simpa [matrixPath,mirror,map_list_prod,List.map_map,Function.comp_def,bar_atom,bar_swap]
    using hh

end

theorem mirror_reduced {l : List (List ℤ)} (hr : Reduced l) : Reduced (l.map mirror) := by
  intro w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hn,hc⟩ := hr _ ha
  refine ⟨by simpa [mirror] using hn,(List.isChain_map _).mpr ?_⟩
  exact hc.imp (by intro i j h; simp [flipIndex,h])

private theorem mirror_ends (a : List ℤ) (ha : a ≠ []) :
    (profile (mirror a)).i = 1-(profile a).i ∧ (profile (mirror a)).j = 1-(profile a).j := by
  induction a with
  | nil => contradiction
  | cons i l ih =>
    match l with
    | [] => exact ⟨rfl,rfl⟩
    | j::l => exact ⟨rfl,(ih (by simp)).2⟩

theorem mirror_diff {a c : List ℤ} (ha : a ≠ []) (hc : c ≠ []) :
    difference (mirror a) (mirror c) = -difference a c := by
  rw [difference,difference,(mirror_ends a ha).2,(mirror_ends c hc).1]
  omega

end Burau4.TurnCollection.Interior
