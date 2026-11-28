import Proofs.SingleEntry
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.RingDivision

/-! The Heisenberg area normalizes projective last rows over the integral
Laurent ring. -/
namespace Burau4.SingleEntry

open LaurentPolynomial

private abbrev F := FreeGroup Bool
private abbrev D := DualNumber ℤ

private theorem monomial_of_mul_eq_one {f g : R} (h : f * g = 1) :
    ∃ (c k : ℤ), f = C c * T k := by
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  obtain ⟨m, q, hq⟩ := exists_T_pow g
  have hpq : p * q = Polynomial.X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    calc
      Polynomial.toLaurent (p * q) = (f * T n) * (g * T m) := by rw [map_mul, hp, hq]
      _ = T n * T m := by rw [mul_mul_mul_comm f, h, one_mul]
      _ = Polynomial.toLaurent (Polynomial.X ^ (n + m)) := by
        rw [← T_add, Polynomial.toLaurent_X_pow, Nat.cast_add]
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow (Polynomial.prime_X (R := ℤ)) (n + m)).mp
    ⟨q, hpq.symm⟩
  obtain ⟨u, hu⟩ := hassoc.symm
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hm : Polynomial.toLaurent p = C c * T (k : ℤ) := by
    rw [← hu, ← hc, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, mul_comm]
  refine ⟨c, (k : ℤ) - n, ?_⟩
  apply mul_right_cancel₀ (isUnit_T (R := ℤ) (n : ℤ)).ne_zero
  rw [← hp, hm, mul_assoc, ← T_add, sub_add_cancel]

private def dual (a b : ℤ) : D := (a, b)

private theorem dual_mul (a b c d : ℤ) :
    dual a b * dual c d = dual (a * c) (a * d + b * c) := rfl

private def tangentUnit (n : ℤ) : Dˣ :=
  ⟨dual 1 n, dual 1 (-n), by rw [dual_mul]; simp; rfl,
    by rw [dual_mul]; simp; rfl⟩

private def tangentHom : Multiplicative ℤ →* Dˣ where
  toFun p := tangentUnit p.toAdd
  map_one' := by apply Units.ext; rfl
  map_mul' p q := by
    apply Units.ext
    change dual 1 (p.toAdd + q.toAdd) = dual 1 p.toAdd * dual 1 q.toAdd
    rw [dual_mul]
    simp [add_comm]

private def constantUnit : ℤˣ →* Dˣ := Units.map (Int.castRingHom D).toMonoidHom

private def signAtMinusOne (k : ℤ) : ℤ := ((-1 : ℤˣ) ^ k).val

private theorem evalJet_T_formula (k : ℤ) :
    Heisenberg.evalJet (T k) = dual (signAtMinusOne k) (-k * signAtMinusOne k) := by
  rw [Heisenberg.evalJet, eval₂_T]
  have base : Heisenberg.parameter = constantUnit (-1) * tangentHom (Multiplicative.ofAdd (-1)) := by
    apply Units.ext
    apply TrivSqZeroExt.ext <;> rfl
  rw [base, mul_zpow, ← map_zpow, ← map_zpow]
  have ht : (Multiplicative.ofAdd (-1 : ℤ)) ^ k = Multiplicative.ofAdd (-k) := by
    apply Multiplicative.toAdd.injective
    simp
  rw [ht]
  change dual (signAtMinusOne k) 0 * dual 1 (-k) = _
  rw [dual_mul]
  simp [mul_comm]

/-- The eigenvalue of a stabilized projective last row is the Laurent
monomial with exponent minus four times its Heisenberg area. -/
theorem last_entry_of_row_zero (w : F)
    (hx : (rho (foldFree w)).val 2 0 = 0) (hy : (rho (foldFree w)).val 2 1 = 0) :
    (rho (foldFree w)).val 2 2 = T (-4 * (heisenbergQuotient w).area) := by
  let W := rho (foldFree w)
  let f := W.val 2 2
  have hf : f * W⁻¹.val 2 2 = 1 := by
    have h := congrArg (fun M : Burau4.M => M 2 2) (Units.mul_inv W)
    simpa [W, f, Matrix.mul_apply, Fin.sum_univ_three, hx, hy] using h
  obtain ⟨c, k, hmon⟩ := monomial_of_mul_eq_one hf
  obtain ⟨_, _, hjet⟩ := Heisenberg.evalJet_last_entry_of_row_zero w hx hy
  have heval : Heisenberg.evalJet f = dual (c * signAtMinusOne k) (c * (-k * signAtMinusOne k)) := by
    rw [hmon, map_mul, evalJet_T_formula]
    have hc : Heisenberg.evalJet (C c) = dual c 0 := by
      simp [Heisenberg.evalJet]
      rfl
    rw [hc, dual_mul]
    simp
  have eqn := heval.symm.trans hjet
  have hc := congrArg TrivSqZeroExt.fst eqn
  have hd := congrArg TrivSqZeroExt.snd eqn
  change c * signAtMinusOne k = 1 at hc
  change c * (-k * signAtMinusOne k) = 4 * (heisenbergQuotient w).area at hd
  have hk : k = -4 * (heisenbergQuotient w).area := by
    calc
      k = -(c * (-k * signAtMinusOne k)) := by
        rw [show c * (-k * signAtMinusOne k) = -k * (c * signAtMinusOne k) by ring, hc]
        ring
      _ = -4 * (heisenbergQuotient w).area := by rw [hd]; ring
  have hs : signAtMinusOne k = 1 := by
    rw [hk, show -4 * (heisenbergQuotient w).area = 2 * (-2 * (heisenbergQuotient w).area) by ring]
    simp [signAtMinusOne, zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide]
  have hc' : c = 1 := by simpa [hs] using hc
  change f = _
  rw [hmon, hc', map_one, one_mul, hk]

/-- Projectively equal Laurent last rows have the same two signed
folding exponents. -/
theorem signed_exponents_eq_of_sameProjectiveRow (u v : F) (h : SameProjectiveRow u v) :
    (heisenbergQuotient u).x = (heisenbergQuotient v).x ∧
    (heisenbergQuotient u).y = (heisenbergQuotient v).y := by
  obtain ⟨hx, hy⟩ := lower_row_of_cross_products u v h
  obtain ⟨hm, hn, _⟩ := Heisenberg.evalJet_last_entry_of_row_zero (u * v⁻¹) hx hy
  simp only [map_mul, map_inv, Heisenberg.mul_x, Heisenberg.mul_y,
    Heisenberg.inv_x, Heisenberg.inv_y] at hm hn
  exact ⟨by omega, by omega⟩

/-- The integral last row, scaled by the monomial determined by the
Heisenberg area of the folding word. -/
noncomputable def areaNormalizedRow (w : F) : Fin 3 → R :=
  fun i => T (4 * (heisenbergQuotient w).area) * (rho (foldFree w)).val 2 i

/-- Projective equality of Burau last rows is exactly ordinary equality
of the area-normalized Laurent rows. -/
theorem sameProjectiveRow_iff_areaNormalizedRow_eq (u v : F) :
    SameProjectiveRow u v ↔ areaNormalizedRow u = areaNormalizedRow v := by
  constructor
  · intro h
    let w := u * v⁻¹
    obtain ⟨hu, hv⟩ := lower_row_of_cross_products u v h
    have hx : (rho (foldFree w)).val 2 0 = 0 := hu
    have hy : (rho (foldFree w)).val 2 1 = 0 := hv
    have hEndpoint := (signed_exponents_eq_of_sameProjectiveRow u v h).1
    have hArea : (heisenbergQuotient w).area =
        (heisenbergQuotient u).area - (heisenbergQuotient v).area := by
      simp only [w, map_mul, map_inv, Heisenberg.mul_area, Heisenberg.inv_area, Heisenberg.inv_y]
      rw [hEndpoint]
      ring
    have hScalar := last_entry_of_row_zero w hx hy
    have hproduct : rho (foldFree w) * rho (foldFree v) = rho (foldFree u) := by
      simp [w]
    have hrow (i : Fin 3) : (rho (foldFree u)).val 2 i =
        (rho (foldFree w)).val 2 2 * (rho (foldFree v)).val 2 i := by
      have e := congrArg (fun W : Mˣ => W.val 2 i) hproduct
      simpa only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, hx, hy, zero_mul, zero_add]
        using e.symm
    funext i
    simp only [areaNormalizedRow]
    rw [hrow i, hScalar, ← mul_assoc, ← T_add, hArea]
    congr 2
    ring
  · intro h i j
    let a := T (4 * (heisenbergQuotient u).area) (R := ℤ)
    let b := T (4 * (heisenbergQuotient v).area) (R := ℤ)
    let U := (rho (foldFree u)).val
    let V := (rho (foldFree v)).val
    have hrow (i : Fin 3) : a * U 2 i = b * V 2 i := congrFun h i
    change U 2 i * V 2 j = U 2 j * V 2 i
    apply mul_left_cancel₀ (isUnit_T (R := ℤ) (4 * (heisenbergQuotient u).area)).ne_zero
    change a * (U 2 i * V 2 j) = a * (U 2 j * V 2 i)
    calc
      _ = (a * U 2 i) * V 2 j := by ring
      _ = (b * V 2 i) * V 2 j := by rw [hrow i]
      _ = (b * V 2 j) * V 2 i := by ring
      _ = (a * U 2 j) * V 2 i := by rw [hrow j]
      _ = _ := by ring

end Burau4.SingleEntry
