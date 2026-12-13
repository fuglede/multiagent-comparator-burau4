import Proofs.CompassSevenRealize

/-! Two singleton products agree exactly when joining their ends gives a closed matrix path. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

def join (i j k l : ℤ) (p q : List ℤ) :=
  [k,i] :: (cells p ++ [j,l] :: cells q.reverse)

def surround (i : ℤ) (p : List ℤ) (j : ℤ) := i :: (p ++ [j])

theorem flank (i j : ℤ) (p : List ℤ) :
    pathM (surround i p j) = atom i * swap * pathM p * (atom j * swap) := by
  rw [surround,pathM_cons,pathM_append,pathM_cons,pathM_nil,mul_one];simp only [mul_assoc]

theorem path_join (i j k l : ℤ) (p q : List ℤ) :
    matrixPath (join i j k l p q) =
      atom k * pathM (surround i p j) * (pathM (surround k q l))⁻¹ * atom k := by
  have he : matrixPath (join i j k l p q) =
      atom k * atom i * swap * (pathM p * (atom j * atom l * swap * pathM q.reverse)) := by
    simp [join,pathM,matrixPath]
  rw [he,rev_pathM,flank,flank,mul_inv_rev,mul_inv_rev,mul_inv_rev,mul_inv_rev,
    atom_inv,atom_inv,TurnDegrees.swap_inv]
  have twice (x : Mˣ) : swap * (swap*x) = x := by rw [← mul_assoc,swap_square,one_mul]
  simp only [mul_assoc,twice,show atom k * atom k = 1 by
      simpa only [atom_inv] using inv_mul_cancel (atom k),mul_one]

theorem join_iff (i j k l : ℤ) (p q : List ℤ) :
    matrixPath (join i j k l p q) = 1 ↔
      pathM (surround i p j) = pathM (surround k q l) := by
  rw [path_join,mul_eq_one_comm,← mul_assoc,← mul_assoc,
    show atom k * atom k = 1 by simpa only [atom_inv] using inv_mul_cancel (atom k),
    one_mul,mul_inv_eq_one]

theorem reduced_join {i j k l : ℤ} (hi : i ≠ k) (hj : j ≠ l) (p q : List ℤ) :
    Reduced (join i j k l p q) := by
  have hh (u : List ℤ) (w : List ℤ) (h : w ∈ cells u) : w ≠ [] ∧ w.IsChain (· ≠ ·) := by
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp h
    simp
  intro w hw
  simp only [join,List.mem_cons,List.mem_append] at hw
  rcases hw with rfl|hs|rfl|hs
  · simp [Ne.symm hi]
  · exact hh _ _ hs
  · simp [hj]
  · exact hh _ _ hs


theorem join_bound {i j k l : ℤ} {p q : List ℤ} (hi : i ≠ k)
    (he : matrixPath (join i j k l p q) = 1) : p.length = q.length ∧ 6 ≤ p.length := by
  have hh := (join_iff _ _ _ _ _ _).mp he
  have hs := pathM_length hh
  simp [surround] at hs
  refine ⟨hs,?_⟩
  by_contra! h
  have := pathM_seven hh (by simp [surround]; omega)
  exact hi (List.cons.inj this).1

theorem long_path {i j k l : ℤ} {p q : List ℤ} (hi : i ≠ k)
    (he : matrixPath (join i j k l p q) = 1) : 14 ≤ (join i j k l p q).length ∧
      16 ≤ TurnCollection.mass (join i j k l p q) := by
  have := join_bound hi he
  have hc (w : List ℤ) : (cells w).flatten = w := by
    induction w with
    | nil => rfl
    | cons i w ih => simp [cells] at ih ⊢; exact ih
  simp [TurnCollection.mass,join,hc,show ∀ w, (cells w).length = w.length by simp [cells]]
  omega

theorem minimal_split {p q : List ℤ} (hne : p ≠ q) (he : pathM p = pathM q)
    (min : ∀ u v, u ≠ v → pathM u = pathM v → p.length ≤ u.length) :
    ∃ i j k l u v, p = surround i u j ∧ q = surround k v l ∧ i ≠ k ∧ j ≠ l := by
  have hp : 7 < p.length := lt_of_not_ge (fun h => hne (pathM_seven he h))
  have hq := pathM_length he
  obtain ⟨i,u,rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp
    (by omega : 0 < p.length))
  obtain ⟨k,v,rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp
    (by omega : 0 < q.length))
  have hi : i ≠ k := by
    rintro rfl
    rw [pathM_cons,pathM_cons,mul_right_inj] at he
    have := min u v (fun h => hne (by rw [h])) he
    simp at this
  rw [List.length_cons] at hp hq
  rw [List.length_cons] at hq
  have hu := List.dropLast_append_getLast (List.length_pos_iff.mp (by omega : 0 < u.length))
  have hv := List.dropLast_append_getLast (List.length_pos_iff.mp (by omega : 0 < v.length))
  refine ⟨i,_,k,_,u.dropLast,v.dropLast,congrArg (i::·) hu.symm,congrArg (k::·) hv.symm,hi,?_⟩
  intro hj
  have he' := (congrArg (fun z => pathM (i::z)) hu).trans
    (he.trans (congrArg (fun z => pathM (k::z)) hv.symm))
  rw [hj,pathM_cons,pathM_cons,pathM_append,pathM_append,
    ← mul_assoc,← mul_assoc,mul_left_inj] at he'
  have hh := min (i::u.dropLast) (k::v.dropLast) (by simp [hi]) (by
    rw [pathM_cons,pathM_cons]; exact he')
  simp at hh
  omega
end
end Burau4.Compass.Seven
