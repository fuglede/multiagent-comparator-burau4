import Proofs.EvenFold

/-! A Schreier generating set of size ten for the mod-three abelian
cover of the free folding group. -/
namespace Burau4.ThreeCover
open FreeGroup (of)
open scoped commutatorElement
local notation "F" => FreeGroup Bool

abbrev Grid := Multiplicative (ZMod 3 × ZMod 3)
abbrev XY := Multiplicative (ℤ × ℤ)

def endpoint : F →* XY := FreeGroup.lift fun b =>
  Multiplicative.ofAdd (if b then (0,1) else (1,0))

def modThree : XY →* Grid where
  toFun x := Multiplicative.ofAdd (↑x.toAdd.1,↑x.toAdd.2)
  map_one' := by decide
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext (Int.cast_add ..) (Int.cast_add ..)

def residue := modThree.comp endpoint

def cover : Subgroup F := residue.ker

theorem endpoint_zero {w : F} (h : rho (foldFree w) = 1) : endpoint w = 1 := by
  have hh : ⁅EvenFold.even,EvenFold.even⁆ ≤ endpoint.ker := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change endpoint ⁅x,y⁆ = 1
    rw [map_commutatorElement,(Commute.all _ _).commutator_eq]
  exact hh (EvenFold.mem_commutator_even_of_rho_eq_one h)

theorem mem_of_endpoint {w : F} (h : endpoint w = 1) : w ∈ cover := by
  change modThree (endpoint w) = 1
  rw [h,map_one]

def rep (p : Grid) : F := of false ^ p.toAdd.1.val * of true ^ p.toAdd.2.val

private def step (p : Grid) (b : Bool) :=
  rep p * of b * (rep (p * residue (of b)))⁻¹

def gen : Fin 10 → F :=
  ![step (Multiplicative.ofAdd (2,0)) false,
    step (Multiplicative.ofAdd (0,2)) true,
    step (Multiplicative.ofAdd (1,2)) true,
    step (Multiplicative.ofAdd (2,2)) true,
    step (Multiplicative.ofAdd (0,1)) false,
    step (Multiplicative.ofAdd (1,1)) false,
    step (Multiplicative.ofAdd (2,1)) false,
    step (Multiplicative.ofAdd (0,2)) false,
    step (Multiplicative.ofAdd (1,2)) false,
    step (Multiplicative.ofAdd (2,2)) false]

private theorem section_rep (p : Grid) : residue (rep p) = p := by
  rw [rep,map_mul,map_pow,map_pow]
  simp only [residue,MonoidHom.comp_apply,endpoint,FreeGroup.lift_apply_of]
  fin_cases p <;> decide

private theorem residue_step (p : Grid) (b : Bool) : step p b ∈ cover := by
  change residue (step p b) = 1
  rw [step,map_mul,map_inv,section_rep,map_mul,section_rep,mul_inv_cancel]

def basis (i : Fin 10) : cover := ⟨gen i, by fin_cases i <;> apply residue_step⟩

private abbrev H := Subgroup.closure (Set.range gen)

private theorem tree (i j : ℕ) :
    of false ^ i * of true ^ j * of true * (of false ^ i * of true ^ (j+1))⁻¹ ∈ H := by
  rw [pow_succ,← mul_assoc,mul_inv_cancel]; exact H.one_mem

private theorem trunk (i : ℕ) :
    of false ^ i * of true ^ (0:ℕ) * of false *
      (of false ^ (i+1) * of true ^ (0:ℕ))⁻¹ ∈ H := by
  simp [pow_succ]

private theorem all_steps (p : Grid) (b : Bool) : step p b ∈ H := by
  have hh (i : Fin 10) : gen i ∈ H := Subgroup.subset_closure (Set.mem_range_self i)
  fin_cases p <;> cases b <;>
    first
    | exact hh 0
    | exact hh 1
    | exact hh 2
    | exact hh 3
    | exact hh 4
    | exact hh 5
    | exact hh 6
    | exact hh 7
    | exact hh 8
    | exact hh 9
    | exact trunk 0
    | exact trunk 1
    | exact tree 0 0
    | exact tree 0 1
    | exact tree 1 0
    | exact tree 1 1
    | exact tree 2 0
    | exact tree 2 1

private theorem rewrite_at (w : F) (p : Grid) :
    rep p * w * (rep (p * residue w))⁻¹ ∈ H := by
  induction w using FreeGroup.induction_on generalizing p with
  | one => simp
  | of b => exact all_steps p b
  | inv_of b ih =>
    rw [map_inv]
    simpa [mul_assoc] using H.inv_mem (ih (p * (residue (of b))⁻¹))
  | mul w v hw hv =>
    rw [map_mul,← mul_assoc p]
    simpa [mul_assoc] using H.mul_mem (hw p) (hv (p * residue w))

theorem generates : Subgroup.closure (Set.range basis) = ⊤ := by
  apply Subgroup.map_injective cover.subtype_injective
  rw [MonoidHom.map_closure,Subgroup.map_top,Subgroup.range_subtype,← Set.range_comp]
  change H = cover
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact (basis i).property
  · intro w hw
    have h : residue w = 1 := hw
    have h1 : rep 1 = 1 := by
      change of false ^ (0 : ℕ) * of true ^ (0 : ℕ) = 1
      simp
    simpa [h,h1] using rewrite_at w 1


private def edge : Fin 10 → ℕ × ℕ × Bool × ℕ × ℕ :=
  ![(2,0,false,0,0),(0,2,true,0,0),(1,2,true,1,0),(2,2,true,2,0),
    (0,1,false,1,1),(1,1,false,2,1),(2,1,false,0,1),
    (0,2,false,1,2),(1,2,false,2,2),(2,2,false,0,2)]

def sample {A : Type*} [Group A] (x y : A) (i : Fin 10) :=
  let (u,v,b,r,s) := edge i
  x^u * y^v * (if b then y else x) * (x^r * y^s)⁻¹

theorem on_basis {A : Type*} [Group A] (f : F →* A) (i : Fin 10) :
    f (basis i) = sample (f (of false)) (f (of true)) i := by
  have he : (basis i).val = sample (of false) (of true) i := by fin_cases i <;> rfl
  rw [he]
  simp [sample,apply_ite f]

theorem kills_shift (f : F →* Multiplicative (Fin 3)) (w : cover) : f w = 1 := by
  have hx : (⊤ : Subgroup cover) ≤ (f.comp cover.subtype).ker := by
    rw [← generates]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change f (basis i) = 1
    rw [on_basis]
    generalize f (of false) = x
    generalize f (of true) = y
    have hc (z : Multiplicative (Fin 3)) : z^3 = 1 := by fin_cases z <;> decide
    fin_cases i <;> simp [sample,edge,mul_comm,mul_assoc]
    all_goals first | rw [← pow_succ',hc] | simp [pow_two,← mul_assoc]
  exact hx (Subgroup.mem_top w)

end Burau4.ThreeCover
