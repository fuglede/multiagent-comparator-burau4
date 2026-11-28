import Proofs.SecondJet
import Mathlib.Data.ZMod.Basic

/-! Exact limits of the second Taylor specialization on the fifth layer. -/
namespace Burau4.SecondJet
open FirstJet (F a b c d layer)
open scoped commutatorElement

private abbrev K := ZMod 32
private abbrev M₂ := Matrix (Fin 2) (Fin 2) K

private def shift (n : K) : M₂ˣ := ⟨!![1,n;0,1], !![1,-n;0,1],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]⟩
private def dil : M₂ˣ := ⟨!![3,0;0,1], !![11,0;0,1], by decide, by decide⟩

private def affine : F →* M₂ˣ := FreeGroup.lift fun i => if i then shift 1 else dil

private theorem affine_gen (i : Bool) : affine (FreeGroup.of i) = if i then shift 1 else dil :=
  FreeGroup.lift_apply_of ..

private theorem affine_c : affine c = shift 2 := by
  rw [show c = ⁅a,b⁆ from rfl, map_commutatorElement, affine_gen, affine_gen]
  apply Units.ext; decide

private theorem bracket_shift (n : K) (i : Bool) :
    ⁅shift n,affine (FreeGroup.of i)⁆ = shift (if i then 0 else -2*n) := by
  rw [affine_gen]
  cases i <;> apply Units.ext <;> revert n <;> decide

private def next (v : K) (i : Bool) : K := if i then 0 else -2*v

private theorem affine_three (i : Bool) : affine (wordThree i) = shift (next 2 i) := by
  have h : wordThree i = ⁅c,FreeGroup.of i⁆ := by cases i <;> rfl
  rw [h,map_commutatorElement,affine_c,bracket_shift]
  rfl

private theorem affine_five (i j k : Bool) :
    affine (wordFive ((i,j),k)) = shift (next (next (next 2 i) j) k) := by
  change affine ⁅⁅wordThree i, FreeGroup.of j⁆, FreeGroup.of k⁆ = _
  rw [map_commutatorElement,map_commutatorElement,affine_three,bracket_shift,bracket_shift]
  rfl

private theorem kills_sixth_affine : layer 5 ≤ affine.ker := by
  rw [generate_six]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨⟨⟨⟨i,j⟩,k⟩,l⟩,rfl⟩
  change affine ⁅wordFive ((i,j),k),FreeGroup.of l⁆ = 1
  rw [map_commutatorElement,affine_five,bracket_shift]
  cases i <;> cases j <;> cases k <;> cases l <;> apply Units.ext <;> decide

section CubicCertificate

set_option maxHeartbeats 2500000

private abbrev Cubic := DualNumber Coeff
private abbrev P := Matrix (Fin 3) (Fin 3) Cubic
local instance : DecidableEq (DualNumber ℤ) := inferInstanceAs (DecidableEq (ℤ × ℤ))
local instance : DecidableEq Coeff := inferInstanceAs (DecidableEq (DualNumber ℤ × DualNumber ℤ))
local instance : DecidableEq Cubic := inferInstanceAs (DecidableEq (Coeff × Coeff))

-- The three nilpotent variables give factors 2 and 6 on the full quadratic and cubic terms.
private def cubic (p q r s : ℤ) : Cubic := (((p,q),(q,2*r)),((q,2*r),(2*r,6*s)))

private def cubicParameter : Cubicˣ :=
  ⟨cubic (-1) 1 0 0, cubic (-1) (-1) (-1) (-1), by decide, by decide⟩

private noncomputable def evalCubic : R →+* Cubic :=
  @LaurentPolynomial.eval₂ ℤ _ Cubic _ (Int.castRingHom Cubic) cubicParameter

private noncomputable def cubicJet : F →* Pˣ :=
  (Units.map (evalCubic.mapMatrix (m := Fin 3)).toMonoidHom).comp (rho.comp foldFree)

private def cubicA : Pˣ :=
  ⟨!![cubic 1 1 1 1, cubic (-1) (-1) (-1) (-1), 0;
     0, 1, 0;
     0, cubic (-1) 1 0 0, cubic 1 (-1) 0 0],
   !![cubic 1 (-1) 0 0, 1, 0;
     0, 1, 0;
     0, 1, cubic 1 1 1 1], by decide, by decide⟩

private def cubicB : Pˣ :=
  ⟨!![0, cubic (-1) (-2) (-3) (-4), cubic 1 2 3 4;
     0, cubic 1 1 1 1, cubic 0 (-2) (-1) (-1);
     cubic (-1) 1 0 0, cubic (-1) 0 0 0, cubic 2 (-1) 0 0],
   !![cubic 2 (-1) 0 0, cubic 1 1 1 1, cubic (-1) (-1) (-1) (-1);
     cubic 0 2 (-1) 0, cubic 1 1 1 1, 0;
     1, cubic 1 1 1 1, 0], by decide, by decide⟩

private theorem cubicJet_gen (i : Bool) :
    cubicJet (FreeGroup.of i) = if i then cubicB else cubicA := by
  apply Units.ext
  change ((rho (foldFree (FreeGroup.of i))).val.map evalCubic) = _
  rw [rho_foldFree_of]
  have ht : evalCubic t = cubic (-1) 1 0 0 := by
    simp [evalCubic, t, LaurentPolynomial.eval₂_T, cubicParameter]
  have hu : evalCubic (LaurentPolynomial.T (-1)) = cubic (-1) (-1) (-1) (-1) := by
    simp [evalCubic, LaurentPolynomial.eval₂_T]
    rfl
  have hu₂ : evalCubic (LaurentPolynomial.T (-2)) = cubic 1 2 3 4 := by
    rw [show (LaurentPolynomial.T (-2) : R) = LaurentPolynomial.T (-1) ^ 2 by
      rw [LaurentPolynomial.T_pow]; norm_num, map_pow, hu]
    decide
  cases i <;> apply Matrix.ext <;> intro j k <;> fin_cases j <;> fin_cases k <;>
    simp [foldMatrix, Matrix.map_apply, cubicA, cubicB, ht, hu, hu₂] <;> decide

private def cubicBlindMatrix : Pˣ := ⁅⁅⁅⁅cubicA,cubicB⁆,cubicA⁆,cubicA⁆,cubicA⁆

private theorem blind_word_cubic_coefficient :
    ((cubicJet (wordFive ((false,false),false))).val 0 1).snd.snd.snd = -36 := by
  change ((cubicJet ⁅⁅⁅⁅a,b⁆,a⁆,a⁆,a⁆).val 0 1).snd.snd.snd = -36
  simp only [map_commutatorElement, cubicJet_gen, Bool.false_eq_true, ite_false, ite_true]
  change (cubicBlindMatrix.val 0 1).snd.snd.snd = -36
  decide

private theorem blind_word_integral_nontrivial : rho (foldFree (wordFive ((false,false),false))) ≠ 1 := by
  intro hw
  have h : cubicJet (wordFive ((false,false),false)) = 1 := by simp [cubicJet, hw]
  have h01 := congrArg (fun m : Pˣ => (m.val 0 1).snd.snd.snd) h
  rw [blind_word_cubic_coefficient] at h01
  exact (by decide : (-36 : ℤ) ≠ 0) h01

end CubicCertificate

/-- The second Taylor specialization kills the basic commutator [a,b] after
three successive brackets with a.
Its class in γ₅/γ₆ is nonzero and its integral Burau matrix is nonidentity. -/
theorem quadratic_blind_word :
    let w := wordFive ((false,false),false)
    w ∈ layer 4 ∧ w ∉ layer 5 ∧ jet w = 1 ∧ rho (foldFree w) ≠ 1 := by
  let w := wordFive ((false,false),false)
  have hm : w ∈ layer 4 := by rw [generate_five]; exact Subgroup.subset_normalClosure ⟨_,rfl⟩
  have hn : w ∉ layer 5 := by
    intro h
    have e : affine w = 1 := kills_sixth_affine h
    change affine (wordFive ((false,false),false)) = 1 at e
    rw [affine_five] at e
    exact (by decide : shift (next (next (next 2 false) false) false) ≠ 1) e
  have hq : jet w = 1 := by
    exact quadratic_same_letter
  have hr : rho (foldFree w) ≠ 1 := blind_word_integral_nontrivial
  exact ⟨hm,hn,hq,hr⟩

/-- The quadratic kernel strictly interpolates the two successive layers. -/
theorem quadratic_kernel_bounds : layer 5 < jet.ker ∧ jet.ker < layer 4 := by
  refine ⟨lt_of_le_of_ne kills_sixth ?_, lt_of_le_of_ne quadratic_ker_le_fifth ?_⟩
  · intro he
    obtain ⟨_,hn,hq,_⟩ := quadratic_blind_word
    exact hn (he ▸ (show wordFive ((false,false),false) ∈ jet.ker from hq))
  · intro he
    apply quadratic_mixed_nontrivial
    change wordFive ((false,true),false) ∈ jet.ker
    rw [he,generate_five]
    exact Subgroup.subset_normalClosure ⟨_,rfl⟩

end Burau4.SecondJet
