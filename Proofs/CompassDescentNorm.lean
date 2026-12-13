import Proofs.CompassParityFirst

/-! The orbit of the last column preserves a Hermitian form and two divisibilities. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

structure Orbit (v : Col) : Prop where
  norm : sq v.x + sq v.y + Sides.S*sq v.c=Sides.S
  left : B 0 ∣ v.x
  right : B 0 ∣ v.y

variable {v : Col} {h i : ℤ}

theorem sq_shift (k : ℤ) (x : R) : sq (T k*x)=sq x := by
  simp only [sq,map_mul,invert_T]
  rw [mul_mul_mul_comm,← T_add,add_neg_cancel,T_zero,one_mul]

theorem Orbit.initial : Orbit Gate.origin := by
  constructor <;> simp [Gate.origin,sq]

theorem Orbit.step (a : Orbit v) : Orbit (Col.step v) := by
  have t := balance_mirror v.pair
  simp only [balance,Col.pair] at t
  refine ⟨?_,?_,a.left⟩
  · simp only [Col.step,Col.pair]
    linear_combination a.norm - t
  exact dvd_add (dvd_mul_of_dvd_right a.right _) (dvd_mul_right _ _)

theorem Orbit.move (a : Orbit v) (d : Bool) (k : ℤ) : Orbit (pivot d k v) := by
  cases d
  · change Orbit ⟨T (-k)*v.x,T k*v.y,v.c⟩
    refine ⟨?_,dvd_mul_of_dvd_right a.left _,dvd_mul_of_dvd_right a.right _⟩
    simp only [sq_shift]; exact a.norm
  change Orbit ⟨T (-k)*v.y,T k*v.x,v.c⟩
  refine ⟨?_,dvd_mul_of_dvd_right a.right _,dvd_mul_of_dvd_right a.left _⟩
  simp only [sq_shift,add_comm (sq v.y) (sq v.x)]
  exact a.norm

theorem point_orbit (p : Parity.Letter) (w : Walk) : Orbit (point p w) := by
  induction w generalizing p with
  | nil => rw [point_start]; exact Orbit.initial.step
  | cons q w ih => rw [point_move]; exact ((ih q).move (changeDir p q) (disp p q)).step

theorem Orbit.wide (u : Orbit v) (a : Col.Peak v.x h)
    (b : Col.Peak v.dual.x i) : 3≤h+i := by
  obtain ⟨y,e⟩ := u.left
  have n : y≠0 := by intro n; exact a.ne (by rw [e,n,mul_zero])
  obtain ⟨j,l,f,t⟩ := finite_ends n
  have g : TurnDegrees.Ends v.x (1+j) (2+l) := e.symm ▸ ends_reflection.2.1.mul f
  have r := a.unique g.hi
  have s := b.unique g.lo
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
