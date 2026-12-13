import Proofs.CompassCuspAxis

/-! Merge adjacent equal labels using the square-zero identity. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

def reduced (l : List Axis) :=
  (∀ a ∈ l, a.n ≠ 0) ∧ l.IsChain (fun a b => a.label ≠ b.label)

def join (x y : Axis) : Axis := ⟨y.v, x.n+y.n,y.orbit⟩

def keep (x : Axis) (l : List Axis) := if x.n = 0 then l else x::l

def push (x : Axis) : List Axis → List Axis
  | [] => keep x []
  | y::l => if x.label = y.label then keep (join x y) l else keep x (y::l)

def cancel (l : List Axis) := l.foldr push []

def flat (l : List Ray.Cmd) := cancel (axes l) = []

theorem keep_reduced (x : Axis) (l : List Axis) (hr : reduced l)
    (hc : (x::l).IsChain fun a b => a.label ≠ b.label) : reduced (keep x l) := by
  unfold keep
  split
  · exact hr
  · exact ⟨by simpa using And.intro ‹x.n ≠ 0› hr.1,hc⟩

theorem push_reduced (x : Axis) (l : List Axis) (hr : reduced l) : reduced (push x l) := by
  cases l with
  | nil => exact keep_reduced _ _ hr (by simp)
  | cons y l =>
    rw [push]
    split
    · exact keep_reduced _ _ ⟨fun z hz => hr.1 z (List.mem_cons_of_mem _ hz),hr.2.tail⟩
        (by rw [List.isChain_cons]; exact List.isChain_cons.mp hr.2)
    · exact keep_reduced _ _ hr (List.isChain_cons_cons.mpr ⟨‹_›,hr.2⟩)

theorem cancel_reduced (l : List Axis) : reduced (cancel l) := by
  induction l with
  | nil => exact ⟨by simp [cancel],by simp [cancel]⟩
  | cons x l ih => exact push_reduced _ _ ih

theorem shear_pair (k : ℕ) (x y : Axis) (h : x.label = y.label) :
    shear k x * shear k y = shear k (join x y) := by
  have he : y.label * y.label = 0 := y.orbit.square
  have ht : (join x y).label = y.label := rfl
  have hc : coeff (join x y) = coeff x + coeff y := by simp [coeff,join,mul_add]
  simp only [shear,term,h,ht,hc,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,
    mul_smul_comm,he,smul_zero,add_smul,smul_add]
  abel

theorem keep_prod (k : ℕ) (x : Axis) (l : List Axis) :
    prod k (keep x l) = shear k x * prod k l := by
  unfold keep
  split
  · simp [shear,term,coeff,‹x.n = 0›]
  · rfl

theorem push_prod (k : ℕ) (x : Axis) (l : List Axis) :
    prod k (push x l) = shear k x * prod k l := by
  cases l with
  | nil => exact keep_prod _ _ _
  | cons y l =>
    rw [push]
    split
    · rw [keep_prod,← shear_pair k x y ‹_›,mul_assoc]
      rfl
    · exact keep_prod _ _ _

theorem cancel_prod (k : ℕ) (l : List Axis) : prod k (cancel l) = prod k l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show cancel (x::l) = push x (cancel l) from rfl,push_prod,ih]
    rfl

end
end Burau4.Compass.Cusp
