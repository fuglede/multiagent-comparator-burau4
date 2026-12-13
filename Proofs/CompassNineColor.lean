import Proofs.CompassNinePotential

/-! Color the nine starting states. A P at a colored point or
a Q at an uncolored point counts as a disagreement. -/
namespace Burau4.Compass.Nine
noncomputable section

abbrev Color := I → Bool

def roll (d : Bool) (x : Color) : Color :=
  if d then ![x 0,x 8,x 1,x 6,x 2,x 4,x 3,x 5,x 7]
  else ![x 7,x 0,x 5,x 1,x 3,x 2,x 4,x 6,x 8]

def carry (x : Color) : List Bool → Color
  | [] => x
  | d::r => roll d (carry x r)

theorem rolled (x : Color) (d : Bool) (i : I) : roll d x (move d i) = x i := by
  cases d <;> fin_cases i <;> rfl

theorem carried (x : Color) (w : List Bool) (i : I) :
    carry x w (finish i w) = x i := by
  induction w with
  | nil => rfl
  | cons d w ih => rw [carry,finish,rolled,ih]

def pop (x : Color) : ℤ := ∑ i, flag (x i)

theorem reindex (x : Color) (w : List Bool) (f : I → ℤ) :
    ∑ i, flag (x i) * f (finish i w) = ∑ i, flag (carry x w i) * f i := by
  let e : I ≃ I := Equiv.ofBijective _ (exit_bijective w)
  rw [← e.sum_comp (fun i => flag (carry x w i) * f i)]
  simp only [e,Equiv.ofBijective_apply,carried]

theorem pop_carry (x : Color) (w : List Bool) : pop (carry x w) = pop x := by
  simpa [pop] using (reindex x w (fun _ => 1)).symm

def value (x : Color) := phi (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)

def errorAt (x : Color) (d : Bool) : ℤ := if d then flag (x 0) else 1 - flag (x 8)

def errors (x : Color) : List Bool → ℤ
  | [] => 0
  | d::r => errorAt (carry x r) d + errors x r

def increment (i : I) (w : List Bool) : ℤ :=
  3*weight i w + ((w.count true : ℤ) - w.count false)

def score (x : Color) (w : List Bool) := ∑ i, flag (x i) * increment i w

theorem score_cons (x : Color) (d : Bool) (w : List Bool) :
    score x (d::w) = score (carry x w) [d] + score x w := by
  have he (i : I) : increment i (d::w) = increment (finish i w) [d] + increment i w := by
    have := weight_append i [d] w
    simp only [List.singleton_append] at this
    unfold increment
    cases d <;> simp only [List.count_cons,List.count_nil] <;> omega
  simp only [score,he,mul_add,Finset.sum_add_distrib,reindex x w (fun i => increment i [d])]


theorem scored (x : Color) (d : Bool) :
    value x + gain (pop x) ≤ factorAt (pop x) * score x [d] +
      36 * errorAt x d + value (roll d x) := by
  let v := -2*flag (x 0) + 2*flag (x 1) + flag (x 2) + flag (x 4) - flag (x 5) +
    flag (x 6) - 2*flag (x 7) + 3*flag (x 8)
  have he : pop x = flag (x 0) + flag (x 1) + flag (x 2) + flag (x 3) + flag (x 4) +
      flag (x 5) + flag (x 6) + flag (x 7) + flag (x 8) := by
    simp only [pop,I,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
    rfl
  have hs : score x [d] = if d then pop x - 9*flag (x 0) else 3*v - pop x := by
    have hu (i : I) : increment i [d] = (if d then ![-8,1,1,1,1,1,1,1,1] else
        ![-7,5,2,-1,2,-4,2,-7,8] : I → ℤ) i := by
      cases d <;> fin_cases i <;> decide
    rw [score,he]
    simp only [hu,I,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    cases d <;> simp [v] <;> ring
  have hh := certificate (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
  rw [hs,he]
  cases d
  · exact hh.2
  · exact hh.1

end
end Burau4.Compass.Nine
