import Proofs.QuaternionBracket
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

/-! On every lower central layer of the quaternion cover the
first possible coefficient is an additive matrix invariant. -/
namespace Burau4.QuaternionCover
open NormalizedReflectionFrame Subgroup
open scoped commutatorElement
noncomputable section

variable {x : F} {n : ℕ} {A B : Mat}

theorem Term.unique (ha : Term x n A) (hb : Term x n B) : A = B := by
  obtain ⟨X,hx,rfl⟩ := ha
  obtain ⟨Y,hy,rfl⟩ := hb
  have he : root^n • (X-Y) = 0 := by
    rw [smul_sub,sub_eq_zero]
    exact add_left_cancel (hx.symm.trans hy)
  have hz : X-Y = 0 := by
    apply Matrix.ext
    intro i j
    exact regular_pow n (congrArg (fun Z : Large => Z i j) he)
  rw [sub_eq_zero.mp hz]

theorem Term.one (n : ℕ) : Term 1 n 0 :=
  ⟨0,by simp,by apply Matrix.ext; intro i j; simp⟩

theorem Term.lower (ha : Term x (n+1) A) : Term x n 0 := by
  obtain ⟨X,hx,_⟩ := ha
  refine ⟨root • X,?_,?_⟩
  · rw [hx,pow_succ,mul_smul]
  · apply Matrix.ext
    intro i j
    change reduce (root * X i j) = 0
    rw [map_mul,reduce_root,zero_mul]

def filtration (n : ℕ) : Subgroup F where
  carrier := {x | ∃ A, Term x (n+1) A}
  one_mem' := ⟨_,Term.one _⟩
  mul_mem' := by
    rintro x y ⟨A,hA⟩ ⟨B,hB⟩
    exact ⟨_,hA.mul hB (Nat.succ_pos _)⟩
  inv_mem' := by
    rintro x ⟨A,hA⟩
    exact ⟨_,hA.inv (Nat.succ_pos _)⟩

theorem lowerCentral_le (n : ℕ) : cover.lowerCentralSeries n ≤ filtration n := by
  induction n with
  | zero =>
    intro x h
    exact ⟨_,first_term ⟨x,h⟩⟩
  | succ n ih =>
    apply commutator_le.mpr
    intro x hx y hy
    obtain ⟨A,hA⟩ := ih hx
    exact ⟨_,hA.comm (first_term ⟨y,hy⟩) (Nat.succ_pos _) one_pos⟩

private theorem exists_term (n : ℕ) (u : cover.lowerCentralSeries n) :
    ∃ A, Term u (n+1) A := lowerCentral_le n u.property

def initial (n : ℕ) : cover.lowerCentralSeries n →* Multiplicative Mat where
  toFun u := Multiplicative.ofAdd (exists_term n u).choose
  map_one' := congrArg Multiplicative.ofAdd ((exists_term n 1).choose_spec.unique (Term.one _))
  map_mul' u v := congrArg Multiplicative.ofAdd
    ((exists_term n (u*v)).choose_spec.unique
      ((exists_term n u).choose_spec.mul (exists_term n v).choose_spec (Nat.succ_pos _)))

theorem initial_term (n : ℕ) (u : cover.lowerCentralSeries n) :
    Term u (n+1) (initial n u).toAdd := (exists_term n u).choose_spec

theorem initial_zero {n : ℕ} (u : cover.lowerCentralSeries n) (h : rho (foldFree u) = 1) :
    initial n u = 1 :=
  Multiplicative.toAdd.injective ((initial_term n u).zero h)

theorem initial_deeper {n : ℕ} (u : cover.lowerCentralSeries n)
    (h : (u : F) ∈ cover.lowerCentralSeries (n+1)) : initial n u = 1 :=
  Multiplicative.toAdd.injective ((initial_term n u).unique
    (initial_term (n+1) ⟨u,h⟩).lower)

theorem initial_comm {n : ℕ} (x : cover.lowerCentralSeries n) (y : cover) :
    (initial (n+1) ⟨⁅(x : F),(y : F)⁆,commutator_mem_commutator x.property y.property⟩).toAdd =
      bracket (initial n x).toAdd (direction (vector y)) :=
  (initial_term _ _).unique ((initial_term n x).comm (first_term y) (Nat.succ_pos _) one_pos)

end
end Burau4.QuaternionCover
