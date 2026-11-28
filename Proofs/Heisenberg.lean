import Proofs.FoldGenerators
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring

/-! The action on first-order deformations of the vector (1,0,1) at t = -1
detects the integral Heisenberg quotient of the free group of folding words. -/
namespace Burau4

/-- Integral Heisenberg coordinates. For a path in the two generators the
first two coordinates give its endpoint. For a closed path the third gives
its signed area, with the positively oriented unit square having area one. -/
@[ext] structure Heisenberg where
  x : ℤ
  y : ℤ
  area : ℤ
  deriving DecidableEq

namespace Heisenberg

instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩
instance : Mul Heisenberg := ⟨fun p q => ⟨p.x + q.x, p.y + q.y, p.area + q.area + p.x*q.y⟩⟩
instance : Inv Heisenberg := ⟨fun p => ⟨-p.x, -p.y, -p.area + p.x*p.y⟩⟩

@[simp] theorem mul_x (p q : Heisenberg) : (p*q).x = p.x + q.x := rfl
@[simp] theorem mul_y (p q : Heisenberg) : (p*q).y = p.y + q.y := rfl
@[simp] theorem mul_area (p q : Heisenberg) : (p*q).area = p.area + q.area + p.x*q.y := rfl

@[simp] theorem one_x : (1 : Heisenberg).x = 0 := rfl
@[simp] theorem one_y : (1 : Heisenberg).y = 0 := rfl
@[simp] theorem one_area : (1 : Heisenberg).area = 0 := rfl
@[simp] theorem inv_x (p : Heisenberg) : p⁻¹.x = -p.x := rfl
@[simp] theorem inv_y (p : Heisenberg) : p⁻¹.y = -p.y := rfl
@[simp] theorem inv_area (p : Heisenberg) : p⁻¹.area = -p.area + p.x*p.y := rfl

instance : Group Heisenberg where
  mul_assoc p q r := by ext <;> simp <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp

def step : Bool → Heisenberg
  | false => ⟨1, 0, 0⟩
  | true => ⟨0, 1, 0⟩

end Heisenberg

/-- Coordinates of a folding word in the integral Heisenberg group. -/
def heisenbergQuotient : FreeGroup Bool →* Heisenberg := FreeGroup.lift Heisenberg.step

namespace Heisenberg

private def axisX : Multiplicative ℤ →* Heisenberg where
  toFun z := ⟨z.toAdd, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

private def axisY : Multiplicative ℤ →* Heisenberg where
  toFun z := ⟨0, z.toAdd, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

private def axisCenter : Multiplicative ℤ →* Heisenberg where
  toFun z := ⟨0, 0, z.toAdd⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

private theorem axis_zpow (f : Multiplicative ℤ →* Heisenberg) (n : ℤ) :
    f (Multiplicative.ofAdd 1) ^ n = f (Multiplicative.ofAdd n) := by
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

/-- The two generator images generate the full integral Heisenberg group. -/
theorem quotient_surjective : Function.Surjective heisenbergQuotient := by
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  let c := a * b * a⁻¹ * b⁻¹
  have ha : heisenbergQuotient a = axisX (Multiplicative.ofAdd 1) := by
    simp [a, heisenbergQuotient, step, axisX]
  have hb : heisenbergQuotient b = axisY (Multiplicative.ofAdd 1) := by
    simp [b, heisenbergQuotient, step, axisY]
  have hc : heisenbergQuotient c = axisCenter (Multiplicative.ofAdd 1) := by
    simp [c, ha, hb, axisX, axisY, axisCenter]
    rfl
  intro p
  refine ⟨b^p.y * a^p.x * c^p.area, ?_⟩
  simp only [map_mul, map_zpow, ha, hb, hc, axis_zpow]
  ext <;> simp [axisX, axisY, axisCenter]

private abbrev D := DualNumber ℤ
private abbrev J := Matrix (Fin 3) (Fin 3) D

private def dual (a b : ℤ) : D := (a, b)

@[simp] private theorem dual_fst (a b : ℤ) : (dual a b).fst = a := rfl
@[simp] private theorem dual_snd (a b : ℤ) : (dual a b).snd = b := rfl

/-- The tangent parameter -1+ε is invertible, with inverse -1-ε. -/
def parameter : Dˣ :=
  ⟨dual (-1) 1, dual (-1) (-1), by apply TrivSqZeroExt.ext <;> rfl, by apply TrivSqZeroExt.ext <;> rfl⟩

noncomputable def evalJet : R →+* D :=
  LaurentPolynomial.eval₂ (Int.castRingHom D) parameter

noncomputable def jet : FreeGroup Bool →* Jˣ :=
  (Units.map (evalJet.mapMatrix (m := Fin 3)).toMonoidHom).comp (rho.comp foldFree)

/-- The orbit of the constant vector (1,0,1) under the first-order action. -/
private def vector (p : Heisenberg) : Fin 3 → D :=
  ![dual 1 (p.x + 2*p.y - 2*p.x*p.y + 4*p.area),
    dual 0 (-2*p.y), dual 1 (-p.x - 2*p.x*p.y + 4*p.area)]

private theorem jet_step (i : Bool) (p : Heisenberg) :
    (jet (FreeGroup.of i)).val.mulVec (vector p) = vector (step i * p) := by
  change ((rho (foldFree (FreeGroup.of i))).val.map evalJet).mulVec _ = _
  rw [rho_foldFree_of]
  have ht : evalJet t = dual (-1) 1 := by
    simp [evalJet, t, LaurentPolynomial.eval₂_T, parameter]
  have hu : evalJet (LaurentPolynomial.T (-1)) = dual (-1) (-1) := by
    simp [evalJet, LaurentPolynomial.eval₂_T]
    rfl
  cases i <;> funext j <;> fin_cases j <;> apply TrivSqZeroExt.ext <;>
    simp [foldMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
      ht, hu, vector, step, sq] <;>
    ring

private theorem jet_action (w : FreeGroup Bool) (p : Heisenberg) :
    (jet w).val.mulVec (vector p) = vector (heisenbergQuotient w * p) := by
  induction w using FreeGroup.induction_on generalizing p with
  | one => simp
  | of i => simpa [heisenbergQuotient] using jet_step i p
  | inv_of i ih =>
    have eqn := congrArg ((jet (FreeGroup.of i))⁻¹.val.mulVec) (ih ((heisenbergQuotient (FreeGroup.of i))⁻¹ * p))
    simpa [Matrix.mulVec_mulVec] using eqn.symm
  | mul u v ihu ihv =>
    simp only [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ihv, ihu, mul_assoc]

/-- A zero in each of the first two entries of the last Laurent row forces
zero signed exponent sums. The last entry then records four times the
Heisenberg area in the first-order specialization. -/
theorem evalJet_last_entry_of_row_zero (w : FreeGroup Bool)
    (hx : (rho (foldFree w)).val 2 0 = 0) (hy : (rho (foldFree w)).val 2 1 = 0) :
    let p := heisenbergQuotient w
    p.x = 0 ∧ p.y = 0 ∧
      evalJet ((rho (foldFree w)).val 2 2) = (1, 4 * p.area) := by
  let p := heisenbergQuotient w
  let z := evalJet ((rho (foldFree w)).val 2 2)
  have action (v : Heisenberg) : z * vector v 2 = vector (p * v) 2 := by
    have h := congrFun (jet_action w v) 2
    change ((rho (foldFree w)).val.map evalJet).mulVec (vector v) 2 = _ at h
    simpa [z, p, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply, hx, hy] using h
  have hz : z = dual 1 (-p.x - 2*p.x*p.y + 4*p.area) := by
    have hv : vector 1 2 = 1 := by rfl
    have h := action 1
    rw [hv, mul_one, mul_one] at h
    simpa [vector] using h
  have snd_dual_mul (a b c d : ℤ) : (dual a b * dual c d).snd = a*d + b*c := rfl
  have ha := congrArg TrivSqZeroExt.snd (action (step false))
  have hb := congrArg TrivSqZeroExt.snd (action (step true))
  rw [hz] at ha hb
  simp [vector, step, snd_dual_mul] at ha hb
  ring_nf at ha hb
  have hpx : p.x = 0 := by linarith
  have hpy : p.y = 0 := by linarith
  exact ⟨hpx, hpy, by simpa [hpx, hpy, dual] using hz⟩

private theorem vector_eq_one {p : Heisenberg} (h : vector p = vector 1) : p = 1 := by
  have hx := congrArg (fun v : Fin 3 → D => (v 0).snd) h
  have hy := congrArg (fun v : Fin 3 → D => (v 1).snd) h
  have hz := congrArg (fun v : Fin 3 → D => (v 2).snd) h
  change p.x + 2*p.y - 2*p.x*p.y + 4*p.area = 0 at hx
  change -2*p.y = 0 at hy
  change -p.x - 2*p.x*p.y + 4*p.area = 0 at hz
  have y_zero : p.y = 0 := by omega
  rw [y_zero] at hx hz
  simp only [mul_zero, sub_zero] at hx hz
  ext <;> change _ = 0 <;> omega

/-- The first-order matrix records the signed exponent sums and lattice area. -/
theorem quotient_eq_one_of_jet_eq_one {w : FreeGroup Bool} (h : jet w = 1) :
    heisenbergQuotient w = 1 := by
  apply vector_eq_one
  simpa [h] using (jet_action w 1).symm

end Heisenberg

/-- A word acting trivially has zero exponent sums and zero signed area. -/
theorem heisenberg_eq_one_of_rho_eq_one {w : FreeGroup Bool}
    (h : rho (foldFree w) = 1) : heisenbergQuotient w = 1 := by
  apply Heisenberg.quotient_eq_one_of_jet_eq_one
  simp [Heisenberg.jet, h]

/-- Every nonzero power of the commutator of two nonzero powers of the
folding generators has nonidentity Burau matrix. -/
theorem folding_commutator_zpow_ne_one {m n k : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) :
    rho ((foldA^m * foldB^n * (foldA^m)⁻¹ * (foldB^n)⁻¹)^k) ≠ 1 := by
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  let c := a^m * b^n * (a^m)⁻¹ * (b^n)⁻¹
  have ha : heisenbergQuotient a = Heisenberg.axisX (Multiplicative.ofAdd 1) := by
    simp [a, heisenbergQuotient, Heisenberg.step, Heisenberg.axisX]
  have hb : heisenbergQuotient b = Heisenberg.axisY (Multiplicative.ofAdd 1) := by
    simp [b, heisenbergQuotient, Heisenberg.step, Heisenberg.axisY]
  have hc : heisenbergQuotient c = Heisenberg.axisCenter (Multiplicative.ofAdd (m*n)) := by
    simp only [c, map_mul, map_inv, map_zpow, ha, hb, Heisenberg.axis_zpow]
    ext <;> simp [Heisenberg.axisCenter, Heisenberg.axisX, Heisenberg.axisY]
  have hw : foldFree c = foldA^m * foldB^n * (foldA^m)⁻¹ * (foldB^n)⁻¹ := by
    simp [c, a, b, foldFree]
  intro h
  rw [← hw, ← map_zpow] at h
  have hz := heisenberg_eq_one_of_rho_eq_one h
  rw [map_zpow, hc, ← map_zpow] at hz
  have hz' := congrArg Heisenberg.area hz
  simp [Heisenberg.axisCenter, hm, hn, hk] at hz'

end Burau4
