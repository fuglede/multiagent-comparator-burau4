import Proofs.CompassMiddleThird

/-! All three residue sums of the scalar modulo three are zero or one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {v : Col} {x : F2}

theorem int_square (i : ℤ) : i ≤ i*i := by
  rcases le_or_gt i 0 with h|h
  · exact h.trans (mul_self_nonneg i)
  exact le_mul_of_one_le_right h.le h

theorem third_bound (f : R) : mom 0 f ≤ third 0 (sq f) := by
  rw [← sum_third,sq,third_pair]
  exact add_le_add (add_le_add (int_square _) (int_square _)) (int_square _)

theorem third_small (h : Based v) : third 0 (sq (Col.flat v)) ≤ 2 := by
  obtain ⟨p,f,m,a,b,c,hp,hf,hm⟩ := factors h
  have n := reduce_norm h.orbit a c
  have r := (augments b hf n).1
  have u := third_bound p
  have w := third_bound m
  rw [n,map_add,map_add,third_one,third_weight,r,map_sub,map_add,third_one]
  omega

theorem binary_sum {a b c : ℤ} (e : a+b+c=2) (u : a*a+b*b+c*c≤2) :
    0≤a ∧ a≤1 ∧ 0≤b ∧ b≤1 ∧ 0≤c ∧ c≤1 := by
  have l (i : ℤ) (t : i*i ≤ i) : 0 ≤ i ∧ i≤1 := by
    constructor <;> nlinarith
  have := int_square a
  have := int_square b
  have := int_square c
  exact ⟨(l a (by omega)).1,(l a (by omega)).2,(l b (by omega)).1,
    (l b (by omega)).2,l c (by omega)⟩

theorem third_binary (x : F2) (i : ℤ) :
    let f := T i*observable x
    0≤third 0 f ∧ third 0 f≤1 ∧ 0≤third 1 f ∧ third 1 f≤1 ∧ 0≤third 2 f ∧ third 2 f≤1 := by
  obtain ⟨j,e⟩ := centre x
  rw [← observable_left (-j)]
  have t := third_small (based e)
  obtain ⟨_,f,_,_,b,_,_,hf,_⟩ := factors (based e)
  dsimp only [observable]
  apply binary_sum
  · rw [sum_third,b]
    norm_num [(moments_mul _ _).1,Modes.slope,mom_t,m_zero,hf]
  rw [← third_pair]
  exact (show third 0 (sq (T i*Col.flat (Gate.tailCol (crossGen^(-j)*x)))) ≤ 2 by
    rw [sq_shift]; exact t)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
