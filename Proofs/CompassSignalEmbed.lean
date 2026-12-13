import Proofs.CompassSevenTests

/-! The countable free group on a^i b⁻¹ a^i has a concrete decoder. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

abbrev Words := FreeGroup ℤ
def axisGen := FreeGroup.of false
def crossGen := FreeGroup.of true

def embed : Words →* F :=
  FreeGroup.lift fun i : ℤ => axisGen^i * crossGen⁻¹ * axisGen^i

theorem embed_of (i : ℤ) :
    embed (FreeGroup.of i) = axisGen^i * crossGen⁻¹ * axisGen^i :=
  FreeGroup.lift_apply_of

private abbrev State := ℤ × Words

private def shift (n : ℤ) : Equiv.Perm State where
  toFun x := (x.1+n,x.2)
  invFun x := (x.1-n,x.2)
  left_inv x := by simp
  right_inv x := by simp

private def jump : Equiv.Perm State where
  toFun x := (-x.1,FreeGroup.of x.1 * x.2)
  invFun x := (-x.1,(FreeGroup.of (-x.1))⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

private def decoder : F →* Equiv.Perm State :=
  FreeGroup.lift fun d : Bool => if d then jump⁻¹ else shift 1

private theorem decoder_axis (i : ℤ) : decoder (axisGen^i) = shift i := by
  rw [map_zpow,axisGen,decoder,FreeGroup.lift_apply_of]
  change shift 1 ^ i = _
  induction i using Int.induction_on with
  | zero => ext x <;> simp [shift]
  | succ n ih =>
    rw [zpow_add,zpow_one,ih]
    ext x <;> simp [shift]; omega
  | pred n ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,ih]
    ext x <;> simp [shift,sub_eq_add_neg]; omega

private theorem decode (w x : Words) :
    decoder (embed w) (0,x) = (0,w*x) := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i =>
    have hj : decoder crossGen⁻¹ = jump := by
      rw [map_inv,crossGen,decoder,FreeGroup.lift_apply_of]
      exact inv_inv _
    rw [embed_of,map_mul,map_mul,decoder_axis,hj]
    simp [shift,jump]
  | inv_of i ih =>
    rw [map_inv,map_inv]
    apply (decoder (embed (FreeGroup.of i))).injective
    simp [ih]
  | mul u v hu hv =>
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,hv,hu,mul_assoc]

theorem embed_injective : Function.Injective embed := by
  intro u v h
  have he := decode u 1
  rw [h,decode,mul_one,mul_one] at he
  exact congrArg Prod.snd he.symm

theorem collect (w : F) (i : ℤ) :
    ∃ (l : Words) (j : ℤ), axisGen^i * w = embed l * axisGen^j := by
  induction w using FreeGroup.induction_on generalizing i with
  | one => exact ⟨1,i,by simp⟩
  | of d =>
    cases d
    · exact ⟨1,i+1,by simp [zpow_add_one,axisGen]⟩
    · refine ⟨(FreeGroup.of (-i))⁻¹,-i,?_⟩
      rw [map_inv,embed_of,mul_inv_rev,mul_inv_rev,zpow_neg,inv_inv,inv_inv]
      simp [mul_assoc,crossGen]
  | inv_of d _ =>
    cases d
    · exact ⟨1,i-1,by simp [zpow_sub,axisGen]⟩
    · refine ⟨FreeGroup.of i,-i,?_⟩
      rw [embed_of,mul_assoc _ (axisGen^i),zpow_neg,mul_inv_cancel,mul_one]
      rfl
  | mul u v hu hv =>
    obtain ⟨l,j,h⟩ := hu i
    obtain ⟨r,k,g⟩ := hv j
    exact ⟨l*r,k,by rw [← mul_assoc,h,mul_assoc,g,← mul_assoc,map_mul]⟩

end
end Burau4.Compass.Signal
