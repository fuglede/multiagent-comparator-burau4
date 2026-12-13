import Proofs.FoldEquations
import Proofs.QuaternionEngel
import Mathlib.GroupTheory.Solvable

/-! Every virtually solvable subgroup of the folding image is abelian.
Two commutator replacements after taking fourth powers give an explicit
test inside the derived subgroup of a pair. -/
namespace Burau4.FoldRigidity
open NormalizedReflectionFrame QuaternionCover
open scoped commutatorElement
noncomputable section

def image : Subgroup Mˣ := (rho.comp foldFree).range

private theorem fourth (x : F) : x^4 ∈ cover := by
  change project (x^4) = 1
  rw [map_pow]
  have h (q : Q) : q^4 = 1 := by
    rcases q with i|i <;> fin_cases i <;> decide
  exact h _

private theorem unpower {X Y : Mˣ} (hx : X ∈ image) (hy : Y ∈ image)
    {k : ℕ} (hk : k ≠ 0) (h : Commute (X^k) Y) : Commute X Y := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact commute_of_pow hk (x := x) (y := y) h

private theorem step {X Y : Mˣ} (hx : X ∈ image) (hy : Y ∈ image)
    (h : Commute X ⁅X,Y^4⁆) : Commute X (Y^4) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  have he : rho (foldFree ⁅x,⁅x,y^4⁆⁆) = 1 := by
    simpa only [map_commutatorElement,map_pow,MonoidHom.comp_apply] using h.commutator_eq
  have hh := engel (x := x) ⟨_,fourth y⟩ he
  change rho (foldFree ⁅x,y^4⁆) = 1 at hh
  simp only [map_commutatorElement,map_pow,commutatorElement_eq_one_iff_commute] at hh
  exact hh

theorem commute_deep_iff {X Y : Mˣ} (hx : X ∈ image) (hy : Y ∈ image) :
    Commute ⁅X^4,Y^4⁆ ⁅⁅X^4,Y^4⁆,X^4⁆ ↔ Commute X Y := by
  constructor
  · intro h
    have hu : ⁅X^4,Y^4⁆ ∈ image := by
      rw [commutatorElement_def]
      exact image.mul_mem (image.mul_mem (image.mul_mem (image.pow_mem hx _) (image.pow_mem hy _))
        (image.inv_mem (image.pow_mem hx _))) (image.inv_mem (image.pow_mem hy _))
    have hh := step hu hx h
    have he := step (image.pow_mem hx 4) hy hh.symm
    exact unpower hx hy (k := 4) (by decide)
      (unpower hy (image.pow_mem hx 4) (k := 4) (by decide) he.symm).symm
  · intro h
    rw [((h.pow_left 4).pow_right 4).commutator_eq]
    exact Commute.one_left _

variable {G : Type*} [Group G] (f : G →* Mˣ) (hf : ∀ g, f g ∈ image)
include hf

private theorem descent (n : ℕ)
    (h : ∀ x ∈ Subgroup.derivedSeries G n, ∀ y ∈ Subgroup.derivedSeries G n, Commute (f x) (f y)) :
    ∀ x y, Commute (f x) (f y) := by
  induction n with
  | zero => exact fun x y => h x (Subgroup.mem_top _) y (Subgroup.mem_top _)
  | succ n ih =>
    apply ih
    intro x hx y hy
    let D := Subgroup.derivedSeries G n
    have hu := Subgroup.commutator_mem_commutator (D.pow_mem hx 4) (D.pow_mem hy 4)
    have hv := Subgroup.commutator_mem_commutator (D.commutator_le_self hu) (D.pow_mem hx 4)
    apply (commute_deep_iff (hf x) (hf y)).mp
    simpa only [map_commutatorElement,map_pow] using h _ hu _ hv

theorem solvable_abelian [Group.IsSolvable G] (x y : G) : Commute (f x) (f y) := by
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := G)
  apply descent f hf n _ x y
  simp [hn]

theorem virtually_solvable_abelian (H : Subgroup G) [Group.IsSolvable H] (hi : H.index ≠ 0)
    (x y : G) : Commute (f x) (f y) := by
  obtain ⟨n,hn,_,hx⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi x
  obtain ⟨m,hm,_,hy⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi y
  have he := solvable_abelian (f.comp H.subtype) (fun v => hf v) ⟨_,hx⟩ ⟨_,hy⟩
  change Commute (f (x^n)) (f (y^m)) at he
  rw [map_pow,map_pow] at he
  exact unpower (hf x) (hf y) hn.ne'
    (unpower (hf y) (image.pow_mem (hf x) n) hm.ne' he.symm).symm

end
end Burau4.FoldRigidity
