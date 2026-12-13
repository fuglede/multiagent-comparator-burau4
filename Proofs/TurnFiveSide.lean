import Proofs.TurnRoot
import Proofs.TurnSingles

/-! Recovering the two outer differences forces a palindromic
connector in a six-turn square. A double turn cannot fix its column. -/
namespace Burau4.TurnCollection.Sides
open LaurentPolynomial TurnDegrees Interior NormalizedReflectionFrame
noncomputable section

def five (a b c d e : ℤ) := [a]::side b c d e

theorem middle_five (a b c d e : ℤ) :
    col (five a b c d e) 1 = middle a b c d e := by
  have ht : col [[e]] 0 = 0 ∧ col [[e]] 1 = -P ∧ col [[e]] 2 = C' e := by
    simpa [col,matrixPath,Matrix.one_apply] using next e []
  have ha := next a (side b c d e)
  have hb := next b [[c],[d],[e]]
  have hc := next c [[d],[e]]
  have hd := next d [[e]]
  rw [five,ha.2.1,(columns b c d e).1,side,hb.2.2,hc.1,hc.2.2,hd.1,hd.2.1,
    hd.2.2,ht.1,ht.2.1,ht.2.2,bc d e,X,middle,neg_sub,T_add (a-e) (d-b)]
  have he : T (a-e) * T (d-b) = (T (a-b) * T (d-e) : R) := by
    rw [← T_add,← T_add,show a-e+(d-b) = a-b+(d-e) by omega]
  rw [he]
  linear_combination J*T (d-e) * bc a b - P^2 * bc a c + P^3 * bc a e

private theorem first_nonzero (a b c d e : ℤ) : col (five a b c d e) 0 ≠ 0 := by
  rw [five,first (by simp) (by simp),(columns b c d e).2,Y]
  obtain ⟨i,j,h⟩ := span (b-e) (d-b) (e-c)
  have hp : P*J ≠ 0 := by intro e; have := (head_P.mul head_J).first; simp [e] at this
  exact mul_ne_zero hp (by intro e; have := h.high; simp [e] at this)


private theorem apply_atom (i : ℤ) (p : List (List ℤ)) :
    twist ((atom i * matrixPath p).val 2 0) = C' i * col p 1 + P * col p 2 := by
  rw [← Matrix.map_apply (f := twist),Units.val_mul,Matrix.map_mul,atom_twisted]
  simp [Matrix.mul_apply,Fin.sum_univ_three,col,P,S,C',neg_sub]

theorem double_fixed {p : List (List ℤ)} {i j : ℤ}
    (h₁ : col ([i,j]::p) 1 = col p 0) (h₂ : col ([i,j]::p) 2 = col p 2)
    (hn : col p 0 ≠ 0) : i = j := by
  have he : atom i * matrixPath ([i,j]::p) = matrixPath ([j]::p) := by
    have hh : atom i * atom i = 1 := by simpa [atom_inv] using inv_mul_cancel (atom i)
    simp [matrixPath,← mul_assoc,hh]
  have hr := apply_atom i ([i,j]::p)
  rw [he,h₁,h₂] at hr
  have h : C' j * col p 0 + P * col p 2 = C' i * col p 0 + P * col p 2 :=
    (next j p).2.2.symm.trans hr
  have hz : (1 + T 1 : R) ≠ 0 := by
    intro e
    have hf := ((head_T 1).add head_one.cap (by decide)).first
    rw [add_comm,e] at hf
    simp at hf
  have hm := mul_left_cancel₀ hz (mul_right_cancel₀ hn (add_right_cancel h))
  have hd := head_T (-j)
  rw [hm] at hd
  have := hd.lt one_ne_zero (head_T _).cap
  have hg := head_T (-i)
  rw [← hm] at hg
  have := hg.lt one_ne_zero (head_T _).cap
  omega

theorem no_seven {i j a b c d e : ℤ} (hne : i ≠ j) :
    matrixPath ([i,j]::five a b c d e) ^ 2 ≠ 1 := by
  intro he
  let l := [i,j]::five a b c d e
  have hs : Reduced l := by
    simp [l,five,side,Reduced,hne]
  have hr : Reduced (l++l) := by simpa [Reduced] using hs
  have hj : Joint l (five e d c b a) [i,j] :=
    joint_of_path (p := l) (q := five a b c d e) hr
      (by simpa only [matrixPath,List.map_append,List.prod_append,pow_two] using he)
  obtain ⟨hy,hx,hz⟩ := hj.columns
  unfold l at hy hx hz
  rw [first (by simp) (by simp [hne]),middle_five,middle_five] at hy
  obtain ⟨hu,hv⟩ := extremes hy
  obtain rfl : a = e := by omega
  obtain rfl : b = d := by omega
  exact hne (double_fixed hx hz (first_nonzero _ _ _ _ _))

end
end Burau4.TurnCollection.Sides
