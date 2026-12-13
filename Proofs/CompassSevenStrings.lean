import Proofs.CompassSevenCubic

/-! A product of singleton turns remembers the number of turns. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

def cells (s : List ℤ) := s.map (fun i => [i])
def pathM (s : List ℤ) := matrixPath (cells s)

theorem pathM_nil : pathM [] = 1 := rfl
theorem pathM_cons (i : ℤ) (s : List ℤ) :
    pathM (i::s) = atom i * swap * pathM s := by simp [pathM,cells,matrixPath]
theorem pathM_append (p q : List ℤ) :
    pathM (p++q) = pathM p * pathM q := by simp [pathM,cells,matrixPath]

theorem pathM_fixed (s : List ℤ) : Fixed (pathM s) := by
  rw [pathM,← rep_path]
  exact fixed_path _

theorem rev_pathM (s : List ℤ) :
    pathM s.reverse = swap * (pathM s)⁻¹ * swap := by
  have he : backwards (cells s) = cells s.reverse := by
    simp [backwards,cells,List.map_reverse]
  rw [pathM,← he,backwards_path]
  rfl

theorem inv_fixed (s : List ℤ) : Fixed (pathM s)⁻¹ := by
  have he : (pathM s)⁻¹ = swap * pathM s.reverse * swap := by
    rw [rev_pathM,← mul_assoc,← mul_assoc,swap_square,one_mul,mul_assoc,swap_square,mul_one]
  rw [he]
  exact (fixed_swap.mul (pathM_fixed _)).mul fixed_swap

theorem cancel_drift {p q : List ℤ} {n m : ℤ} (h : pathM p * A^n = pathM q * A^m) :
    n = m ∧ pathM p = pathM q := by
  have hh : A^(n-m) = (pathM p)⁻¹ * pathM q := by
    rw [zpow_sub,← mul_left_cancel_iff (a := pathM p),← mul_assoc,h,
      mul_inv_cancel_left,mul_assoc,mul_inv_cancel,mul_one]
  have hn := drift_zero (n := n-m) (hh.symm ▸ (inv_fixed p).mul (pathM_fixed q))
  have he := sub_eq_zero.mp hn
  rw [he] at h
  exact ⟨he,mul_right_cancel h⟩

theorem read_length (p : List ℤ) (w : List (List ℤ)) (n : ℤ) :
    height (cells p ++ w) n = height w n - p.length := by
  induction p with
  | nil => simp [cells]
  | cons i p ih =>
    change height ([i] :: (cells p ++ w)) _ = _
    rw [height,ite_eq_right (by simp),ih,List.length_cons]
    omega

theorem pathM_length {p q : List ℤ} (h : pathM p = pathM q) : p.length = q.length := by
  have he : matrixPath (cells p ++ [] :: (cells q.reverse ++ [[]])) = 1 := by
    have hu : ∀ l r, matrixPath (l++r) = matrixPath l * matrixPath r :=
      fun l r => by simp [matrixPath]
    rw [hu,show [] :: (cells q.reverse ++ [[]]) = [[]] ++ (cells q.reverse ++ [[]]) from rfl,
      hu,hu,show matrixPath [[]] = swap by simp [matrixPath]]
    change pathM p * (swap * (pathM q.reverse * swap)) = _
    rw [h,rev_pathM,mul_assoc _ swap swap,swap_square,mul_one,← mul_assoc swap swap,
      swap_square,one_mul,mul_inv_cancel]
  have hu := height_eq he 0
  rw [read_length,height,ite_eq_left (by simp),read_length,List.length_reverse] at hu
  simp [height] at hu
  omega


theorem length_seven {p : List ℤ} (h : p.length = 7) :
    ∃ r a b c d e f, p = [r,a,b,c,d,e,f] := by
  obtain ⟨r,l,rfl,h1⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨a,l,rfl,h2⟩ := List.length_eq_succ_iff.mp h1
  obtain ⟨b,l,rfl,h3⟩ := List.length_eq_succ_iff.mp h2
  obtain ⟨c,l,rfl,h4⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨d,l,rfl,h5⟩ := List.length_eq_succ_iff.mp h4
  obtain ⟨e,l,rfl,h6⟩ := List.length_eq_succ_iff.mp h5
  obtain ⟨f,l,rfl,h7⟩ := List.length_eq_succ_iff.mp h6
  obtain rfl := List.length_eq_zero_iff.mp h7
  exact ⟨_,_,_,_,_,_,_,rfl⟩

theorem pathM_seven {p q : List ℤ} (h : pathM p = pathM q) (hl : p.length ≤ 7) : p = q := by
  let v : List ℤ := List.replicate (7-p.length) 0
  have hp : (p++v).length = 7 := by simp [v]; omega
  have hq : (q++v).length = 7 := by rwa [List.length_append,← pathM_length h,← List.length_append]
  have hs : pathM (p++v) = pathM (q++v) := by rw [pathM_append,pathM_append,h]
  apply List.append_cancel_right (bs := v)
  obtain ⟨r,a,b,c,d,e,f,hp'⟩ := length_seven hp
  obtain ⟨r',a',b',c',d',e',f',hq'⟩ := length_seven hq
  rw [hp',hq'] at hs ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := seven_injective (r := r) (a := a) (b := b) (c := c)
    (d := d) (e := e) (f := f) (r' := r') (a' := a') (b' := b') (c' := c')
    (d' := d') (e' := e') (f' := f') hs
  rfl
end
end Burau4.Compass.Seven
