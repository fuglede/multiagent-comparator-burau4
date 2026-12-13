import Proofs.QuaternionKernel
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

/-! The quaternion test sees words arbitrarily deep in the lower
central series of the derived subgroup. Every abelian cover test
already vanishes at the second term of that series. -/
namespace Burau4.QuaternionCover
open Subgroup
open scoped commutatorElement

local notation "F" => FreeGroup Bool
local notation "a" => FreeGroup.of false

def reflection := (⁅FreeGroup.of true,a⁆ : F)

def nested : ℕ → F
  | 0 => reflection * (a * reflection * a⁻¹)
  | n+1 => ⁅nested n,reflection⁆

theorem depth (n : ℕ) : nested n ∈ (commutator F).lowerCentralSeries n := by
  have hx : reflection ∈ commutator F := commutator_mem_commutator (mem_top (FreeGroup.of true)) (mem_top a)
  induction n with
  | zero =>
    exact mul_mem hx ((inferInstance : (commutator F).Normal).conj_mem reflection hx a)
  | succ n ih => exact commutator_mem_commutator ih hx

/-- This includes the parity and mod-three abelian covers, and places
no restriction on the order of the abelian quotient. -/
theorem abelian_undetected {A : Type*} [CommGroup A] (f : F →* A) (n : ℕ) :
    nested (n+1) ∈ ⁅f.ker,f.ker⁆ := by
  have h := Group.Abelianization.commutator_le_ker f
  apply commutator_mono h h
  exact (commutator F).lowerCentralSeries_antitone (show 1 ≤ n+1 by omega) (depth (n+1))

private theorem double {X Y : Matˣ} {u p : Gaussian}
    (hx : X.val = affine 1 u 0) (hy : Y.val = affine (-1) p 0) :
    (⁅X,Y⁆ : Matˣ) = translation (Multiplicative.ofAdd (u+u,0)) := by
  apply mul_right_cancel (b := Y*X)
  rw [show (⁅X,Y⁆ : Matˣ) * (Y*X) = X*Y from by rw [commutatorElement_def]; group]
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,Units.val_mul,translation_val,hx,hy,compose,compose,compose]
  simp
  congr 1; ring

theorem nested_value (n : ℕ) :
    atI (nested n) = translation (Multiplicative.ofAdd (((2 : Gaussian)^n * ⟨-2,2⟩),0)) := by
  have hx : (atI reflection).val = affine (-1) ⟨0,-2⟩ 0 := crossing.1
  have hy : (atI (a*reflection*a⁻¹)).val = affine (-1) ⟨-2,0⟩ 0 := crossing.2
  induction n with
  | zero =>
    rw [nested,map_mul,pow_zero,one_mul]
    apply Units.ext
    rw [Units.val_mul,hx,hy,translation_val]
    decide
  | succ n ih =>
    rw [nested,map_commutatorElement,ih]
    have he := double (translation_val (Multiplicative.ofAdd (((2 : Gaussian)^n * ⟨-2,2⟩),0))) hx
    rw [he]
    rw [pow_succ',mul_assoc,two_mul]
    rfl

theorem detected (n : ℕ) : atI (nested n) ≠ 1 := by
  intro h
  rw [nested_value,← map_one translation] at h
  have he := translation_injective h
  have him := congrArg (fun x : V => x.toAdd.1.im) he
  change ((2 : Gaussian)^n * ⟨-2,2⟩).im = 0 at him
  have hh : (2 : Gaussian)^n = ((2^n : ℕ) : Gaussian) := by simp
  rw [hh] at him
  simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.im_natCast,QuadraticAlgebra.re_natCast] at him
  simp at him

theorem outside (n : ℕ) : nested n ∉ ⁅cover,cover⁆ := by
  rw [← joint_kernel]
  exact fun h => detected n h.2

theorem nested_ne_one (n : ℕ) : rho (foldFree (nested n)) ≠ 1 :=
  fun h => outside n (mem_commutator_of_rho_eq_one h)

end Burau4.QuaternionCover
