import Proofs.QuaternionCover
import Proofs.NormalizedReflectionFrame
import Mathlib.Algebra.QuadraticAlgebra.Defs

/-! At t = i the last row is a Gaussian translation on the quaternion
cover. It supplies four integral coordinates beyond the parity test. -/
namespace Burau4.QuaternionCover
open NormalizedReflectionFrame EvenFold LaurentPolynomial

abbrev Gaussian := QuadraticAlgebra ℤ (-1) 0
abbrev V := Multiplicative (Gaussian × Gaussian)
abbrev Mat := Matrix (Fin 3) (Fin 3) Gaussian
private def I : Gaussian := ⟨0,1⟩
private def unitI : Gaussianˣ := ⟨I,-I,rfl,rfl⟩

noncomputable def evalI := eval₂ (Int.castRingHom Gaussian) unitI

noncomputable def atI : F →* Matˣ :=
  (Units.map (evalI.mapMatrix (m := Fin 3)).toMonoidHom).comp folded

private def A : Matˣ :=
  ⟨!![I,0,0;0,-I,0;0,0,1],!![-I,0,0;0,I,0;0,0,1],by decide,by decide⟩

private def B : Matˣ :=
  ⟨!![0,-1,0;1,0,0;0,1-I,1],!![0,1,0;-1,0,0;1-I,0,1],by decide,by decide⟩

private theorem atI_a : atI (FreeGroup.of false) = A := by
  apply Units.ext
  change (folded (FreeGroup.of false)).val.map evalI = _
  rw [folded,FreeGroup.lift_apply_of]
  change (Matrix.diagonal ![-T (-1),-t,1]).map evalI = _
  have ht : evalI t = I := by rw [evalI,t,eval₂_T,zpow_one]; rfl
  have hu : evalI (T (-1)) = -I := by rw [evalI,eval₂_T,zpow_neg_one]; rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ht,hu,A]

private theorem atI_b : atI (FreeGroup.of true) = B := by
  apply Units.ext
  change (folded (FreeGroup.of true)).val.map evalI = _
  rw [folded,FreeGroup.lift_apply_of]
  let s := LaurentNorm.s
  change ((!![0,1,0;1,0,0;0,0,1] : M) *
    !![1,0,0;0,s-1,s*(1-T (-1));0,1-t,-(s-1)]).map evalI = _
  have ht : evalI t = I := by rw [evalI,t,eval₂_T,zpow_one]; rfl
  have hu : evalI (T (-1)) = -I := by rw [evalI,eval₂_T,zpow_neg_one]; rfl
  have hs : evalI s = 0 := by
    change evalI (t+T (-1)) = 0
    rw [map_add,ht,hu,add_neg_cancel]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [B,hs,ht]

def affine (d p q : Gaussian) : Mat :=
  !![d,0,0;0,d,0;p,q,1]

theorem compose (d p q e u v : Gaussian) :
    affine d p q * affine e u v = affine (d*e) (p*e+u) (q*e+v) := by
  simp [affine]

private def translationMat : V →* Mat where
  toFun x := affine 1 x.toAdd.1 x.toAdd.2
  map_one' := by decide
  map_mul' x y := by rw [compose]; simp

def translation : V →* Matˣ := translationMat.toHomUnits

theorem translation_injective : Function.Injective translation := by
  intro x y he
  apply Multiplicative.toAdd.injective
  exact Prod.ext (congrArg (fun m : Matˣ => m.val 2 0) he)
    (congrArg (fun m : Matˣ => m.val 2 1) he)

private def table : Fin 5 → Mat :=
  ![affine (-1) 0 0,affine (-1) ⟨0,-2⟩ 0,
    affine (-1) ⟨1,-1⟩ ⟨1,-1⟩,affine 1 ⟨2,0⟩ 0,
    affine (-1) ⟨-1,-1⟩ ⟨1,1⟩]

private theorem atI_gen (j : Fin 5) : (atI (gen j)).val = table j := by
  have g : atI (gen j) = ![A*A,B*A*B⁻¹*A⁻¹,B*B,A*B*A*B⁻¹,A*B*B*A⁻¹] j := by
    fin_cases j <;> simp [gen,atI_a,atI_b]
  rw [g]
  fin_cases j <;> decide

private theorem inv_first : (atI (gen 0))⁻¹ = atI (gen 0) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul,atI_gen,Units.val_one]
  decide

def vectors : Fin 9 → V :=
  ![1,
    Multiplicative.ofAdd (⟨0,2⟩,0),Multiplicative.ofAdd (⟨0,-2⟩,0),
    Multiplicative.ofAdd (⟨-1,1⟩,⟨-1,1⟩),Multiplicative.ofAdd (⟨1,-1⟩,⟨1,-1⟩),
    Multiplicative.ofAdd (⟨2,0⟩,0),Multiplicative.ofAdd (⟨-2,0⟩,0),
    Multiplicative.ofAdd (⟨1,1⟩,⟨-1,-1⟩),Multiplicative.ofAdd (⟨-1,-1⟩,⟨1,1⟩)]

theorem atI_basis (i : Fin 9) : atI (basis i) = translation (vectors i) := by
  change atI (lifts gen i) = _
  rw [map_lifts]
  apply Units.ext
  fin_cases i <;> simp [lifts,inv_first,atI_gen] <;> decide

private theorem range_translation : cover ≤ translation.range.comap atI := by
  intro x hx
  have hh : (⊤ : Subgroup cover) ≤ translation.range.comap (atI.comp cover.subtype) := by
    rw [← generates]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change atI (basis i) ∈ translation.range
    exact ⟨vectors i,(atI_basis i).symm⟩
  have h : atI (cover.subtype ⟨x,hx⟩) ∈ translation.range := hh (Subgroup.mem_top (⟨x,hx⟩ : cover))
  exact h

noncomputable def vector : cover →* V :=
  (MonoidHom.ofInjective translation_injective).symm.toMonoidHom.comp
    ((atI.comp cover.subtype).codRestrict translation.range
      (fun x => range_translation x.property))

theorem translation_vector (x : cover) : translation (vector x) = atI x :=
  congrArg Subtype.val ((MonoidHom.ofInjective translation_injective).apply_symm_apply
    (⟨atI x,range_translation x.property⟩ : translation.range))

theorem vector_basis (i : Fin 9) : vector (basis i) = vectors i :=
  translation_injective ((translation_vector _).trans (atI_basis i))

/-- The basic commutator and its conjugate act by distinct inversions. -/
theorem crossing :
    let a := FreeGroup.of false
    let x := gen 1
    (atI x).val = affine (-1) ⟨0,-2⟩ 0 ∧
    (atI (a*x*a⁻¹)).val = affine (-1) ⟨-2,0⟩ 0 := by
  refine ⟨atI_gen 1,?_⟩
  rw [map_mul,map_mul,map_inv,atI_a,Units.val_mul,Units.val_mul,atI_gen]
  decide

theorem translation_val (x : V) :
    (translation x).val = affine 1 x.toAdd.1 x.toAdd.2 := rfl

def quarterTurn (v : V) : V :=
  Multiplicative.ofAdd (⟨v.toAdd.1.im,-v.toAdd.1.re⟩,⟨-v.toAdd.2.im,v.toAdd.2.re⟩)

theorem rotate_translation (v : V) :
    atI (FreeGroup.of false) * translation v * (atI (FreeGroup.of false))⁻¹ =
      translation (quarterTurn v) := by
  rw [atI_a]
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,translation_val,translation_val]
  change !![I,0,0;0,-I,0;0,0,1] * affine 1 v.toAdd.1 v.toAdd.2 *
    !![-I,0,0;0,I,0;0,0,1] = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [affine,quarterTurn,I] <;> ext <;> simp

end Burau4.QuaternionCover
