import Proofs.CompassHeightsTests

/-! Coordinates of a product of five or six consecutive singleton turns. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


def six (r a b c d e : ℤ) := [r] :: Sides.five a b c d e
def seven (r a b c d e f : ℤ) := [r] :: six a b c d e f

theorem pj : P * J ≠ 0 := by
  have hh := (head_P.mul head_J).first
  intro hz
  simp [hz] at hh

def core (a b c d e : ℤ) : R :=
  P^2 * (P * T (a-e) - T (a-c) - T (c-e)) + J * T (a-e+(d-b))

def aux (a b c d e : ℤ) : R := P + T (c-e) + core a b c d e

def stepFour (b c d e : ℤ) := shape (b-e) (d-b) (e-c)

def stepSix (r a b c d e : ℤ) : R :=
  T (r-a) * aux a b c d e - P * stepFour b c d e

theorem next_xz (a : ℤ) (l : List (List ℤ)) :
    B a * col ([a]::l) 2 = col l 0 + P * col ([a]::l) 1 := by
  rw [(Sides.next a l).2.2,(Sides.next a l).2.1,mul_add,← mul_assoc,bc,sub_self,T_zero,J]
  ring

theorem next_shift (r a : ℤ) (l : List (List ℤ)) :
    B r * col ([a]::l) 2 = T (r-a) * (col l 0 + P * col ([a]::l) 1) := by
  rw [← next_xz,← mul_assoc,B,B,← mul_assoc (T (r-a)) (T a),← T_add,sub_add_cancel]

theorem x_five (a b c d e : ℤ) :
    col (Sides.five a b c d e) 0 = P*J*stepFour b c d e := by
  rw [Sides.five,(Sides.next a _).1,(columns b c d e).2]
  rfl

theorem y_five (a b c d e : ℤ) :
    col (Sides.five a b c d e) 1 = -P^3 + J*core a b c d e := middle_five _ _ _ _ _

theorem z_five (r a b c d e : ℤ) :
    B r * col (Sides.five a b c d e) 2 = T (r-a)*(P*J*aux a b c d e) := by
  rw [Sides.five,next_shift,(columns b c d e).1,← Sides.five,y_five,X,neg_sub,aux]
  apply congrArg (T (r-a) * ·)
  unfold J
  ring

theorem y_six (r a b c d e : ℤ) :
    col (six r a b c d e) 1 = P*J*stepSix r a b c d e := by
  rw [six,(Sides.next r _).2.1,z_five,x_five,stepSix]
  ring

theorem z_six (k r a b c d e : ℤ) :
    B k * col (six r a b c d e) 2 =
      T (k-r) * (P*J*(stepFour b c d e + P*stepSix r a b c d e)) := by
  rw [six,next_shift,x_five,← six,y_six]
  ring

end
end Burau4.Compass.Seven
