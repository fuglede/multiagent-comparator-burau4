import Proofs.CompassIncidenceExclusion

/-! Read a column in the two possible orders of the first two coordinates. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


open Matrix

structure Col where
  x : R
  y : R
  c : R

namespace Col

def ofWord (x : F2) : Col := ⟨X x 0 0,X x 1 0,X x 2 0⟩
def pair (v : Col) : Coord := (v.y,v.c)
def swap (v : Col) : Col := ⟨v.y,v.x,v.c⟩
def step (v : Col) : Col := ⟨(mirror v.pair).1,v.x,(mirror v.pair).2⟩
def change (k : ℤ) (v : Col) : Col := ⟨T (-k)*v.y,T k*v.x,v.c⟩
def run (n : ℕ) (v : Col) := step^[n] v
def seed : Col := ⟨0,1,0⟩

theorem swap_twice (v : Col) : v.swap.swap = v := rfl
theorem run_zero (v : Col) : run 0 v = v := rfl
theorem run_succ (n : ℕ) (v : Col) : run (n+1) v = step (run n v) :=
  Function.iterate_succ_apply' _ _ _

theorem pos (x : F2) : ofWord (crossGen*x) = step (ofWord x) := by
  simp [ofWord,X_mul,cross_X.1,step,pair,mirror,Matrix.mul_apply,Fin.sum_univ_three,exch,refl]

theorem neg (x : F2) : swap (ofWord (crossGen⁻¹*x)) = step (swap (ofWord x)) := by
  simp [ofWord,X_mul,cross_X.2,step,pair,swap,mirror,Matrix.mul_apply,Fin.sum_univ_three,exch,refl]

theorem forward (n : ℕ) (x : F2) :
    ofWord (crossGen^(n:ℤ)*x) = run n (ofWord x) := by
  induction n with
  | zero => simp [run_zero]
  | succ n ih => rw [Nat.cast_succ,add_comm,zpow_add,zpow_one,mul_assoc,pos,ih,run_succ]

theorem backward (n : ℕ) (x : F2) :
    swap (ofWord (crossGen^(-(n:ℤ))*x)) = run n (swap (ofWord x)) := by
  induction n with
  | zero => simp [run_zero]
  | succ n ih =>
    rw [Nat.cast_succ,neg_add_rev,zpow_add,zpow_neg_one,mul_assoc,neg,ih,run_succ]

theorem axis (k : ℤ) (x : F2) :
    ofWord (axisGen^k*x) = change k (swap (ofWord x)) := by
  simp [ofWord,X_mul,axis_matrix,diagonalStep,change,swap]

theorem flip_axis (k : ℤ) (x : F2) :
    swap (ofWord (axisGen^k*x)) = change (-k) (ofWord x) := by
  rw [axis]; simp [swap,change]

theorem start : swap (ofWord 1) = seed := by simp [ofWord,X_one,seed,swap]

theorem start_step : step (ofWord 1) = seed := by
  simp [ofWord,X_one,seed,step,pair,mirror]

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
