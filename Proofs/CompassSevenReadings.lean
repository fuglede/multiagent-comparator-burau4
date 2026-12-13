import Proofs.CompassSevenColumn

/-! Read two overlapping products and an exact exponent from a seven-turn matrix. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


open NormalizedReflectionFrame

theorem last_column (l : List (List ℤ)) (f : ℤ) (i : Fin 3) :
    twist ((matrixPath (l ++ [[f]])).val i 1) = col l i := by
  have he : matrixPath (l ++ [[f]]) = matrixPath l * (atom f * swap) := by
    simp [matrixPath]
  have hs : swap.val.map twist = !![0,1,0;1,0,0;0,0,1] := by
    change (!![0,1,0;1,0,0;0,0,1] : M).map twist = _
    apply Matrix.ext
    intro j k
    fin_cases j <;> fin_cases k <;> simp
  rw [← Matrix.map_apply (f := twist),he,Units.val_mul,Units.val_mul,Matrix.map_mul,
    Matrix.map_mul,hs,atom_twisted]
  simp [Matrix.mul_apply,Fin.sum_univ_three,col]

theorem low_five (a b c d e : ℤ) :
    ∃ h : R, col (Sides.five a b c d e) 1 = T (a-e+(d-b)) + P^2*h := by
  refine ⟨-P + J*(P*T (a-e)-T (a-c)-T (c-e)) - (1+J)*T (a-e+(d-b)),?_⟩
  rw [y_five,core,J]
  ring

theorem low_seven (r a b c d e f : ℤ) :
    ∃ h : R, B 0 * col (seven r a b c d e f) 2 = T (b-c+e-f-r) + P^2*h := by
  obtain ⟨g,hg⟩ := low_five b c d e f
  have hx : col (six a b c d e f) 0 = T (b-f+(e-c)) + P^2*g :=
    (Sides.next a _).1.trans hg
  refine ⟨T (0-r) * (g - col (six a b c d e f) 0 +
    T (r-a) * (J * (stepFour c d e f + P * stepSix a b c d e f))),?_⟩
  rw [seven,next_shift,(Sides.next r _).2.1,z_six,hx,
    show b-c+e-f-r=0-r+(b-f+(e-c)) by omega,T_add (0-r)]
  ring

variable {r a b c d e f r' a' b' c' d' e' f' : ℤ}

structure Reads (r a b c d e f r' a' b' c' d' e' f' : ℤ) : Prop where
  left : stepSix r a b c d e = stepSix r' a' b' c' d' e'
  right : stepSix a b c d e f = stepSix a' b' c' d' e' f'
  five : core a b c d e = core a' b' c' d' e'
  scaled : T (-r)*(stepFour b c d e + P*stepSix r a b c d e) =
    T (-r')*(stepFour b' c' d' e' + P*stepSix r' a' b' c' d' e')
  low : b-c+e-f-r = b'-c'+e'-f'-r'

theorem read_matrix (he : matrixPath (seven r a b c d e f) =
    matrixPath (seven r' a' b' c' d' e' f')) :
    Reads r a b c d e f r' a' b' c' d' e' f' := by
  have hm (i : Fin 3) : col (seven r a b c d e f) i = col (seven r' a' b' c' d' e' f') i :=
    by rw [col,col,he]
  have ht (i : Fin 3) : col (six r a b c d e) i = col (six r' a' b' c' d' e') i := by
    rw [← last_column _ f,← last_column _ f']
    exact congrArg (fun M : Mˣ => twist (M.val i 1)) he
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := ht 1
    rwa [y_six,y_six,mul_right_inj' pj] at this
  · have := hm 0
    rw [seven,seven,(Sides.next r _).1,(Sides.next r' _).1] at this
    rwa [y_six,y_six,mul_right_inj' pj] at this
  · have := ht 0
    rw [six,six,(Sides.next r _).1,(Sides.next r' _).1,y_five,y_five] at this
    exact mul_left_cancel₀ (right_ne_zero_of_mul pj) (add_left_cancel this)
  · have hh := congrArg (B 0 * ·) (ht 2)
    rwa [z_six,z_six,zero_sub,zero_sub,mul_left_comm _ (P*J),mul_left_comm _ (P*J),
      mul_right_inj' pj] at hh
  · obtain ⟨x,hx⟩ := low_seven r a b c d e f
    obtain ⟨y,hy⟩ := low_seven r' a' b' c' d' e' f'
    exact cube_jet (hx.symm.trans ((congrArg (B 0 * ·) (hm 2)).trans hy))

end
end Burau4.Compass.Seven
