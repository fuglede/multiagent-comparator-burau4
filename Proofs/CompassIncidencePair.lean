import Proofs.CompassIncidenceCertificate

/-! Two operations on the lower entries of the first column. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

abbrev Coord := R × R

def vec (x : F2) : Coord := (X x 1 0,X x 2 0)
def onLine (p : Coord) := p.1 + p.2 = 0

def turn (i : ℤ) (p : Coord) : Coord := (T i * p.1,p.2)
def mirror (p : Coord) : Coord := (-P*p.1+B 0*p.2,C' 0*p.1+P*p.2)

theorem turn_turn (i j : ℤ) (p : Coord) : turn i (turn j p) = turn (i+j) p := by
  simp only [turn,← mul_assoc,← T_add]

theorem turn_zero (p : Coord) : turn 0 p = p := by simp [turn]

theorem turn_left (i : ℤ) (p : Coord) : turn (-i) (turn i p) = p := by
  rw [turn_turn,neg_add_cancel,turn_zero]

theorem turn_right (i : ℤ) (p : Coord) : turn i (turn (-i) p) = p := by
  rw [turn_turn,add_neg_cancel,turn_zero]

theorem mirror_twice (p : Coord) : mirror (mirror p) = p := by
  have he : B 0 * C' 0 = 1-P*P := by rw [bc,sub_self,T_zero,mul_one,J]
  apply Prod.ext <;> simp only [mirror]
  · linear_combination p.1 * he
  · linear_combination p.2 * he

theorem on_mirror {p : Coord} (h : onLine (mirror p)) : onLine (turn 1 p) := by
  have ht : (T 1 : R)*T (-1)=1 := by rw [← T_add,add_neg_cancel,T_zero]
  have e : (T 1 : R)*T 1*((mirror p).1 + (mirror p).2) = -(T 1*p.1+p.2) := by
    simp only [mirror,P,Sides.S,B,C',neg_zero,T_zero,mul_one,one_mul]
    linear_combination (-T 1*p.1 + (-1 - T 1*T 1 - T 1*T (-1))*p.2) * ht
  rw [show (mirror p).1 + (mirror p).2 = 0 from h,mul_zero] at e
  exact neg_eq_zero.mp e.symm

def col (A : M) : Coord := (A 1 0,A 2 0)

theorem col_refl (A : M) : col (refl * A) = mirror (col A) := by
  simp [col,mirror,Matrix.mul_apply,Fin.sum_univ_three,refl]

theorem col_step (i : ℤ) (A : M) : col (diagonalStep i * A) = turn i (col A) := by
  simp [col,turn,diagonalStep]

theorem turn_axis (i : ℤ) (x : F2) :
    vec (color false ^ i * x) = turn i (vec x) := by
  change col (X (axisGen^i*x)) = _
  rw [X_mul,axis_matrix,col_step]
  rfl

theorem turn_other (i : ℤ) (x : F2) :
    vec (color true ^ i * x) = mirror (turn i (mirror (vec x))) := by
  change col (X _) = _
  rw [X_mul,color_matrix,mul_assoc,mul_assoc,col_refl,col_step,col_refl]
  rfl

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
