import Proofs.QuaternionArea
import Proofs.QuaternionKernel
import Proofs.CubeFilter

/-! A necessary condition for a Burau kernel braid, expressed using
products of commutators in the quaternion cover of the folding group. -/
namespace Burau4.QuaternionCover
open NormalizedReflectionFrame Nielsen
open scoped commutatorElement

private theorem comm_append (L R : List (cover × cover)) :
    commWord (L ++ R) = commWord L * commWord R := by simp [commWord]

private theorem comm_inverse (L : List (cover × cover)) :
    commWord (L.reverse.map Prod.swap) = (commWord L)⁻¹ := by
  induction L with
  | nil => simp [commWord]
  | cons p L ih =>
    rw [List.reverse_cons,List.map_append,comm_append,ih]
    simp [commWord,commutatorElement_inv]

private def products : Subgroup F where
  carrier := {x | ∃ L, commWord L = x}
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by rintro _ _ ⟨L,rfl⟩ ⟨R,rfl⟩; exact ⟨_,comm_append L R⟩
  inv_mem' := by rintro _ ⟨L,rfl⟩; exact ⟨_,comm_inverse L⟩

theorem mem_iff_products {w : F} : w ∈ ⁅cover,cover⁆ ↔ ∃ L, commWord L = w := by
  constructor
  · have hh : ⁅cover,cover⁆ ≤ products := by
      apply Subgroup.commutator_le.mpr
      intro x hx y hy
      exact ⟨[(⟨x,hx⟩,⟨y,hy⟩)],by simp [commWord]⟩
    exact fun h => hh h
  · rintro ⟨L,rfl⟩
    induction L with
    | nil => exact Subgroup.one_mem _
    | cons p L ih =>
      exact Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator p.1.property p.2.property) ih

def Refined (w : F) : Prop :=
  ThreeCover.Eligible w ∧ (∃ L, commWord L = w ∧ total L = 0) ∧
  ∀ n (h : w ∈ cover.lowerCentralSeries n), initial n ⟨w,h⟩ = 1

theorem refine_eligible {w : F} (h : ThreeCover.Eligible w) (hk : rho (foldFree w) = 1) :
    Refined w := by
  obtain ⟨L,hL⟩ := mem_iff_products.mp (mem_commutator_of_rho_eq_one hk)
  exact ⟨h,⟨L,hL,total_zero L (by rwa [hL])⟩,fun _ _ => initial_zero _ hk⟩

theorem kernel_braid {x : Braid} (hn : x ≠ 1) (hk : rho x = 1) :
    ∃! w : F, foldFree w = x ∧ ∀ l, Refined (reword l w) := by
  obtain ⟨w,⟨hw,h⟩,hu⟩ := ThreeCover.kernel_braid hn hk
  exact ⟨w,⟨hw,fun l => refine_eligible (h l) ((reword_ker l w).mpr (by rwa [hw]))⟩,
    fun v hv => hu v ⟨hv.1,fun l => (hv.2 l).1⟩⟩

theorem faithful_iff_refined :
    Faithful ↔ ∀ w : F, (∀ l, Refined (reword l w)) → rho (foldFree w) ≠ 1 := by
  rw [ThreeCover.faithful_iff_eligible]
  exact ⟨fun h w hw => h w (fun l => (hw l).1),
    fun h w hw he => h w (fun l => refine_eligible (hw l) ((reword_ker l w).mpr he)) he⟩

end Burau4.QuaternionCover
