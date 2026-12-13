import Proofs.CompassIncidenceReduction

/-! Logarithmic derivatives at minus one, in the same integral frame as the incidence test. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def alt (i : ℕ) : R →+ ℤ := (mom i).comp twist.toAddMonoidHom
def parity (k : ℤ) := if k%2 = 0 then (1:ℤ) else -1

theorem signs (k : ℤ) : parity k = 1 ∨ parity k = -1 := by unfold parity; split <;> simp
theorem parity_neg (k : ℤ) : parity (-k) = parity k := by unfold parity; split <;> split <;> omega
theorem parity_succ (k : ℤ) : parity (k+1) = -parity k := by unfold parity; split <;> split <;> omega

theorem twist_power (k : ℤ) :
    twist (T k) = if k%2 = 0 then T k else -T k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [T_add,map_mul,xt,ih]
    split <;> split <;> first | omega | simp only [mul_neg,neg_mul,neg_neg]
  | pred n ih =>
    rw [sub_eq_add_neg,T_add,map_mul,xu,ih]
    split <;> split <;> first | omega | simp only [mul_neg,neg_mul,neg_neg]

theorem alt_T (i : ℕ) (k : ℤ) : alt i (T k) = parity k*k^i := by
  change mom i (twist (T k)) = _
  rw [twist_power,parity]
  split <;> simp [mom_t]

theorem alt_mul (x y : R) :
    alt 0 (x*y) = alt 0 x * alt 0 y ∧
    alt 1 (x*y) = alt 1 x * alt 0 y + alt 0 x * alt 1 y ∧
    alt 2 (x*y) = alt 2 x * alt 0 y + 2 * alt 1 x * alt 1 y + alt 0 x * alt 2 y := by
  simp only [(show ∀ i f, alt i f = mom i (twist f) from fun _ _ => rfl),map_mul,
    (moments_mul _ _).1,(moments_mul _ _).2,second_mul]
  simp

def valueN (x : F2) := (X x).map (alt 0)
def linear (x : F2) := (X x).map (alt 1)
def quad (x : F2) := (X x).map (alt 2)

theorem value_mulN (x y : F2) : valueN (x*y) = valueN x * valueN y := by
  ext i j
  simp [valueN,X_mul,Matrix.mul_apply,Fin.sum_univ_three,(alt_mul _ _).1]

theorem linear_mul (x y : F2) :
    linear (x*y) = linear x * valueN y + valueN x * linear y := by
  ext i j
  simp [linear,valueN,X_mul,Matrix.mul_apply,Fin.sum_univ_three,(alt_mul _ _).2.1]
  ring

theorem quad_mul (x y : F2) :
    quad (x*y) = quad x * valueN y + (2:ℕ) • (linear x * linear y) + valueN x * quad y := by
  rw [two_smul]
  ext i j
  simp [quad,linear,valueN,X_mul,Matrix.mul_apply,Fin.sum_univ_three,(alt_mul _ _).2.2]
  ring

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
