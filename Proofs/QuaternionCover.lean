import Proofs.EvenFold
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! The quaternion cover refines the parity cover by one binary
coordinate. We use both lifts of each edge of its Schreier graph. -/
namespace Burau4.QuaternionCover
open EvenFold
open scoped commutatorElement

local notation "F" => FreeGroup Bool
local notation "a" => FreeGroup.of false
local notation "b" => FreeGroup.of true

abbrev Q := QuaternionGroup 2

def label : Bool → Q
  | false => .a 1
  | true => .xa 0

def project : F →* Q := FreeGroup.lift label

def cover := project.ker

private def central : Subgroup Q where
  carrier := {x | x = 1 ∨ x = .a 2}
  one_mem' := Or.inl rfl
  inv_mem' := by rintro x (rfl|rfl) <;> decide
  mul_mem' := by rintro x y (rfl|rfl) (rfl|rfl) <;> decide

private theorem project_gen (i : Fin 5) : project (gen i) =
    ![QuaternionGroup.a 2,.a 2,.a 2,1,.a 2] i := by
  have hu (j : Bool) : project (FreeGroup.of j) = label j := FreeGroup.lift_apply_of
  fin_cases i <;> simp [gen,hu] <;> decide

theorem project_even (x : F) (hx : x ∈ even) :
    project x = 1 ∨ project x = .a 2 := by
  have hh : (⊤ : Subgroup even) ≤ central.comap (project.comp even.subtype) := by
    rw [← even_generates]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change project (gen i) = 1 ∨ project (gen i) = .a 2
    rw [project_gen]
    fin_cases i <;> decide
  exact hh (Subgroup.mem_top (⟨x,hx⟩ : even))

theorem even_commutator_le : ⁅even,even⁆ ≤ cover := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  change project ⁅x,y⁆ = 1
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  rcases project_even x hx with h|h <;> rcases project_even y hy with e|e <;> rw [h,e] <;> decide

def lifts {H : Type*} [Group H] (v : Fin 5 → H) : Fin 9 → H :=
  ![v 0 * v 0,
    v 1 * (v 0)⁻¹,v 0 * v 1,
    v 2 * (v 0)⁻¹,v 0 * v 2,
    v 3,v 0 * v 3 * (v 0)⁻¹,
    v 4 * (v 0)⁻¹,v 0 * v 4]

theorem map_lifts {H K : Type*} [Group H] [Group K] (f : H →* K) (v : Fin 5 → H)
    (i : Fin 9) : f (lifts v i) = lifts (f ∘ v) i := by
  fin_cases i <;> simp [lifts]

theorem coe_lifts (i : Fin 9) : even.subtype (lifts evenGen i) = lifts gen i :=
  map_lifts even.subtype evenGen i

def basis (i : Fin 9) : cover := ⟨lifts gen i,by
  change project (lifts gen i) = 1
  rw [map_lifts]
  have he : project ∘ gen = ![QuaternionGroup.a 2,.a 2,.a 2,1,.a 2] := funext project_gen
  rw [he]
  fin_cases i <;> decide⟩

private def r : F := a*a

def rep : Q → F
  | .a j => ![1,a,r,r*a] j
  | .xa j => ![b,r*(a*b),r*b,a*b] j

theorem project_rep (q : Q) : project (rep q) = q := by
  rcases q with j|j <;> fin_cases j <;> decide

private abbrev H := Subgroup.closure (Set.range (lifts gen))

private theorem at_step (p : Q) (i : Bool) :
    rep p * FreeGroup.of i * (rep (p * label i))⁻¹ ∈ H := by
  have hh (j : Fin 9) : lifts gen j ∈ H :=
    Subgroup.subset_closure (Set.mem_range_self j)
  rcases p with j|j <;> fin_cases j <;> cases i
  · change 1 * a * a⁻¹ ∈ H
    simp
  · change 1 * b * b⁻¹ ∈ H
    simp
  · change a * a * r⁻¹ ∈ H
    simp [r,mul_assoc]
  · change a * b * (a*b)⁻¹ ∈ H
    simp [mul_assoc]
  · change r * a * (r*a)⁻¹ ∈ H
    simp [r,mul_assoc]
  · change r * b * (r*b)⁻¹ ∈ H
    simp [r,mul_assoc]
  · change (r*a) * a * 1⁻¹ ∈ H
    simpa [lifts,gen,r,mul_assoc] using hh 0
  · change (r*a) * b * (r*(a*b))⁻¹ ∈ H
    simp [r,mul_assoc]
  · change b * a * (r*(a*b))⁻¹ ∈ H
    simpa [lifts,gen,r,mul_assoc] using hh 1
  · change b * b * r⁻¹ ∈ H
    simpa [lifts,gen,r,mul_assoc] using hh 3
  · change (r*(a*b)) * a * (r*b)⁻¹ ∈ H
    simpa [lifts,gen,r,mul_assoc] using hh 6
  · change (r*(a*b)) * b * a⁻¹ ∈ H
    simpa [lifts,gen,r,mul_assoc] using hh 8
  · change (r*b) * a * (a*b)⁻¹ ∈ H
    simpa [lifts,gen,r,mul_assoc] using hh 2
  · change (r*b) * b * 1⁻¹ ∈ H
    simpa [lifts,gen,r,mul_assoc] using hh 4
  · change (a*b) * a * b⁻¹ ∈ H
    simpa [lifts,gen,r,mul_assoc] using hh 5
  · change (a*b) * b * (r*a)⁻¹ ∈ H
    simpa [lifts,gen,r,mul_assoc] using hh 7

private theorem schreier (w : F) (p : Q) :
    rep p * w * (rep (p * project w))⁻¹ ∈ H := by
  induction w using FreeGroup.induction_on generalizing p with
  | one => simp
  | of i => rw [project,FreeGroup.lift_apply_of]; exact at_step _ _
  | inv_of i ih =>
    rw [map_inv]
    simpa [mul_assoc] using H.inv_mem (ih (p * (project (FreeGroup.of i))⁻¹))
  | mul w v hw hv =>
    rw [map_mul,← mul_assoc p]
    simpa [mul_assoc] using H.mul_mem (hw p) (hv (p * project w))

private theorem closure_eq : H = cover := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact (basis i).property
  · intro w hw
    have h : project w = 1 := hw
    have h1 : rep 1 = 1 := rfl
    simpa [h,h1] using schreier w 1

theorem generates : Subgroup.closure (Set.range basis) = ⊤ := by
  apply Subgroup.map_injective cover.subtype_injective
  rw [MonoidHom.map_closure,Subgroup.map_top,Subgroup.range_subtype,← Set.range_comp]
  exact closure_eq

theorem le_even : cover ≤ even := by
  rw [← closure_eq]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  rw [← coe_lifts]
  exact (lifts evenGen i).property

def includeEven : cover →* even := Subgroup.inclusion le_even

theorem include_basis (i : Fin 9) : includeEven (basis i) = lifts evenGen i :=
  Subtype.ext (coe_lifts i).symm

end Burau4.QuaternionCover
