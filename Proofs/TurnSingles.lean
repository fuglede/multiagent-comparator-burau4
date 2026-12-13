import Proofs.TurnForm

/-! Exact first-column expressions for a side made of four
singletons. Swapping the two pairs of exponents can leave the
middle coordinate unchanged. -/
namespace Burau4.TurnCollection.Sides
open LaurentPolynomial TurnDegrees Interior NormalizedReflectionFrame
noncomputable section

def B (k : ℤ) := T k * (S*(1+T (-1)))
def C' (k : ℤ) : R := (1+T 1)*T (-k)

theorem bc (i j : ℤ) : B i * C' j = J * T (i-j) := by
  have he : T 1 * T (-1) = (1 : R) := by rw [← T_add]; exact T_zero
  have hh : S*(1+T (-1))*(1+T 1) = J := by
    unfold J P S
    linear_combination (-T 1 - T (-1))*he
  rw [B,C',← hh,sub_eq_add_neg,T_add]
  ring

theorem next (a : ℤ) (l : List (List ℤ)) :
    col ([a]::l) 0 = col l 1 ∧
    col ([a]::l) 1 = -P * col l 0 + B a * col l 2 ∧
    col ([a]::l) 2 = C' a * col l 0 + P * col l 2 := by
  have hm : matrixPath ([a]::l) = atom a * (swap * matrixPath l) := by
    simp [matrixPath,mul_assoc]
  have hs : swap.val.map twist = !![0,1,0;1,0,0;0,0,1] := by
    change (!![0,1,0;1,0,0;0,0,1] : M).map twist = _
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hh : (matrixPath ([a]::l)).val.map twist =
      (!![1,0,0;0,-P,B a;0,C' a,P] : M) *
        (!![0,1,0;1,0,0;0,0,1] * (matrixPath l).val.map twist) := by
    have hu : (atom a).val.map twist = !![1,0,0;0,-P,B a;0,C' a,P] := by
      rw [atom_twisted]
      simp only [P,neg_sub,B,C',S]
    rw [hm,Units.val_mul,Units.val_mul,Matrix.map_mul,Matrix.map_mul,hs,hu]
  simp only [col,← Matrix.map_apply (f := twist),hh]
  simp [Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct]

def side (a b c d : ℤ) : List (List ℤ) := [[a],[b],[c],[d]]

theorem expand (a b c d : ℤ) :
    shape (a-d) (c-a) (d-b) = P * T (a-d) - T (c-d) - T (a-b) := by
  have h (x : ℤ) : T (x-1) + T x + T (x+1) = P * T x := by
    rw [sub_eq_add_neg,T_add,T_add,P,S]
    ring
  rw [shape,h,show a-d+(c-a) = c-d by omega,show a-d+(d-b) = a-b by omega]

theorem columns (a b c d : ℤ) :
    col (side a b c d) 0 = X (d-b) ∧
    col (side a b c d) 1 = Y (shape (a-d) (c-a) (d-b)) := by
  have h (i : ℤ) : col [[i]] 0 = 0 ∧ col [[i]] 1 = -P ∧ col [[i]] 2 = C' i := by
    have hh := next i []
    simpa [col,matrixPath,Matrix.one_apply] using hh
  have hc := next c [[d]]
  have hb := next b [[c],[d]]
  have ha := next a [[b],[c],[d]]
  simp only [side,ha.1,ha.2.1,hb.1,hb.2.1,hb.2.2,hc.1,hc.2.1,hc.2.2,
    (h d).1,(h d).2.1,(h d).2.2,X,Y,expand,neg_sub,mul_zero,zero_add]
  constructor
  · rw [← bc b d]
    ring
  · linear_combination -P * bc c d - P * bc a b + P^2 * bc a d

theorem first {l : List ℤ} (hn : l ≠ []) (hc : l.IsChain (· ≠ ·))
    (p : List (List ℤ)) : col (l::p) 0 = col p 1 := by
  let U := (l.map atom).prod
  have hp : matrixPath (l::p) = U * (swap * matrixPath p) := mul_assoc _ _ _
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  simp only [col,hp,U,Units.val_mul]
  rw [(data_at l hn hc).1.shape]
  simp [hs,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,Matrix.vecHead,Matrix.vecTail]

private theorem inj : Function.Injective Y := by
  have hp : P*J ≠ 0 := by
    have hh := (head_P.mul head_J).first
    intro hz
    simp [hz] at hh
  exact fun _ _ h => mul_left_cancel₀ hp h

/-- The two four-turn sides have a common middle entry. This would
force the product identity excluded by the signed degree comparison. -/
theorem opposed {a b c d e f g h : ℤ} {l w : List ℤ}
    (hj : Joint (l::side a b c d) (side e f g h) w)
    (hl : 2 ≤ l.length) : False := by
  obtain ⟨hn,hc⟩ := hj.left l (by simp)
  obtain ⟨hy,hx,_⟩ := hj.columns
  have he := product_identity hn hc hx
  obtain ⟨hp,hq⟩ := columns a b c d
  obtain ⟨hr,hs⟩ := columns e f g h
  rw [first hn hc,hq,hs] at hy
  dsimp only at he
  rw [hp,hq,hr,← reverse_atoms] at he
  have hrev : l.reverse.IsChain (· ≠ ·) :=
    List.isChain_reverse.mpr (hc.imp fun _ _ h => Ne.symm h)
  exact incompatible (inj hy) (diagonal hc hl)
    (diagonal hrev (by simpa using hl)) he

theorem no_opposite {a b c d e f g h : ℤ} {l w : List ℤ}
    (hr : Reduced [l,[a],[b],[c],[d],w,[e],[f],[g],[h]]) (hl : 2 ≤ l.length) :
    matrixPath [l,[a],[b],[c],[d],w,[e],[f],[g],[h]] ≠ 1 := by
  intro he
  have hj : Joint (l::side a b c d) (side h g f e) w :=
    joint_of_path (p := l::side a b c d) (q := side e f g h) hr he
  exact opposed hj hl

end
end Burau4.TurnCollection.Sides
