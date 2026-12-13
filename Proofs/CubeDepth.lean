import Proofs.CubeKernel
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

/-! No finite lower central quotient, even together with the parity
cover test, implies the mod-three condition. -/
namespace Burau4.ThreeCover
open CubeWalk Subgroup
open scoped commutatorElement

local notation "F" => FreeGroup Bool
local notation "a" => FreeGroup.of false
local notation "b" => FreeGroup.of true

def nested : ℕ → F
  | 0 => a^2
  | n+1 => ⁅nested n,b^2⁆

private theorem even_pow (i : Bool) : FreeGroup.of i ^ 2 ∈ EvenFold.even := by
  unfold EvenFold.even
  rw [MonoidHom.mem_ker,map_pow]
  cases i <;> rfl

theorem nested_depth (n : ℕ) : nested n ∈ EvenFold.even.lowerCentralSeries n := by
  induction n with
  | zero => exact even_pow false
  | succ n ih => exact commutator_mem_commutator ih (even_pow true)

private theorem moves (n : ℕ) :
    shift (nested n) = 0 ∧
    ¬ (weight (nested n) 0 = weight (nested n) 1 ∧
        weight (nested n) 1 = weight (nested n) 2) := by
  induction n with
  | zero =>
    simp only [nested,weight,shift,walk,map_pow,FreeGroup.lift_apply_of]
    decide
  | succ n ih =>
    have hb : shift (b^2) = 1 := by
      simp only [shift,walk,map_pow,FreeGroup.lift_apply_of]
      rfl
    have hr : shift (nested (n+1)) = 0 := by
      simp [nested,shift,commutatorElement_def]
    have eq : nested (n+1) * (b^2 * nested n) = nested n * b^2 := by
      rw [nested,commutatorElement_def]
      group
    have hw (i : Fin 3) : weight (nested (n+1)) i =
        weight (nested n) i - weight (nested n) (i+1) := by
      have hh := congrArg (fun w => weight w i) eq
      simp only [weight_mul,hb,hr,ih.1,add_zero] at hh
      omega
    refine ⟨hr,?_⟩
    rw [hw 0,hw 1,hw 2,show (2 : Fin 3)+1 = 0 from rfl,show (1 : Fin 3)+1 = 2 from rfl,
      zero_add]
    omega

theorem nested_detected (n : ℕ) : nested n ∉ ⁅cover,cover⁆ := by
  have hh : ⁅cover,cover⁆ ≤ walk.ker := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    have h (u : F) (hu : u ∈ cover) : walk u = SemidirectProduct.inl (walk u).left := by
      have hr : (walk u).right = 1 :=
        kills_shift (SemidirectProduct.rightHom.comp walk) ⟨u,hu⟩
      exact SemidirectProduct.ext rfl hr
    change walk ⁅x,y⁆ = 1
    rw [map_commutatorElement,h x hx,h y hy,← map_commutatorElement,
      (Commute.all _ _).commutator_eq,map_one]
  intro e
  have he : walk (nested n) = 1 := hh e
  exact (moves n).2 (by simp [weight,he])

theorem nested_ne_one (n : ℕ) : rho (foldFree (nested n)) ≠ 1 :=
  fun h => nested_detected n (mem_commutator_of_rho_eq_one h)

end Burau4.ThreeCover
