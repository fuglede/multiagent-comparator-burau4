import Proofs.QuaternionSkew
import Mathlib.GroupTheory.Solvable

/-! Any sequence of replacements of one member of a pair by its
commutator with the other preserves a nonzero leading bracket. -/
namespace Burau4.QuaternionCover
open NormalizedReflectionFrame Subgroup
open scoped commutatorElement

def Separated (x y : F) : Prop :=
  ∃ (m n : ℕ) (A B : Mat), 0 < m ∧ 0 < n ∧ Term x m A ∧ Term y n B ∧
    Skew A ∧ Skew B ∧ bracket A B ≠ 0

def replaceOne (p : F × F) (i : Bool) : F × F :=
  if i then (p.1,⁅p.2,p.1⁆) else (⁅p.1,p.2⁆,p.2)

variable {x y : F}

theorem separated_of_vectors (u v : cover)
    (h : bracket (direction (vector u)) (direction (vector v)) ≠ 0) : Separated u v :=
  ⟨1,1,_,_,one_pos,one_pos,first_term u,first_term v,skew_direction _,skew_direction _,h⟩

theorem Separated.swap (h : Separated x y) : Separated y x := by
  obtain ⟨m,n,A,B,hm,hn,u,v,hA,hB,he⟩ := h
  exact ⟨n,m,B,A,hn,hm,v,u,hB,hA,by rw [bracket_flip]; exact neg_ne_zero.mpr he⟩

theorem Separated.advance (h : Separated x y) : Separated ⁅x,y⁆ y := by
  obtain ⟨m,n,A,B,hm,hn,u,v,hA,hB,he⟩ := h
  exact ⟨m+n,n,_,_,Nat.add_pos_left hm _,hn,u.comm v hm hn,v,hA.comm hB,hB,
    hA.repeat_right hB he⟩

theorem Separated.detect (h : Separated x y) : rho (foldFree ⁅x,y⁆) ≠ 1 := by
  obtain ⟨_,_,_,_,hm,hn,u,v,_,_,he⟩ := h
  exact fun hk => he ((u.comm v hm hn).zero hk)

theorem Separated.left (h : Separated x y) : rho (foldFree x) ≠ 1 := by
  intro e
  apply h.detect
  rw [map_commutatorElement,map_commutatorElement,e]
  simp [commutatorElement_def]

theorem Separated.iterate {p : F × F} (h : Separated p.1 p.2) (l : List Bool) :
    Separated (l.foldl replaceOne p).1 (l.foldl replaceOne p).2 := by
  induction l generalizing p with
  | nil => exact h
  | cons i l ih =>
    apply ih
    cases i
    · exact h.advance
    · exact h.swap.advance.swap

/-- Two replacements at a time move both elements one step deeper
in the derived series. -/
def deeper (x y : F) : ℕ → F × F
  | 0 => (x,y)
  | n+1 =>
    let p := deeper x y n
    (⁅p.1,p.2⁆, ⁅p.2,⁅p.1,p.2⁆⁆)

theorem deeper_mem (x y : F) (n : ℕ) :
    (deeper x y n).1 ∈ Subgroup.derivedSeries F n ∧ (deeper x y n).2 ∈ Subgroup.derivedSeries F n := by
  induction n with
  | zero => exact ⟨mem_top _,mem_top _⟩
  | succ n ih =>
    have hh := commutator_mem_commutator ih.1 ih.2
    exact ⟨hh,commutator_mem_commutator ih.2 (commutator_le_left _ _ hh)⟩

theorem Separated.deeper_pair (h : Separated x y) (n : ℕ) :
    Separated (deeper x y n).1 (deeper x y n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.advance.swap.advance.swap

end Burau4.QuaternionCover
