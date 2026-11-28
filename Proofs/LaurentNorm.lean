import Statement
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Anisotropy of the integral Laurent Hermitian form used in the folding frame. -/
namespace Burau4.LaurentNorm

open Polynomial LaurentPolynomial

noncomputable def s : R := T 1 + T (-1)

noncomputable def scalar (x : R) : R := x * invert x

noncomputable def norm (x y z : R) : R := scalar x + scalar y + s * scalar z

private theorem scalar_mul (d x : R) : scalar (d*x) = scalar d * scalar x := by
  simp only [scalar, map_mul]
  ring

private theorem norm_scale (d x y z : R) :
    norm (d*x) (d*y) (d*z) = scalar d * norm x y z := by
  simp only [norm, scalar_mul]
  ring

private theorem scalar_ne_zero {x : R} (hx : x ≠ 0) : scalar x ≠ 0 := by
  apply mul_ne_zero hx
  intro h
  exact hx ((invert (R := ℤ)).injective (h.trans (map_zero invert).symm))

private theorem scalar_T (n : ℤ) : scalar (T n) = 1 := by
  rw [scalar, invert_T, ← T_add, add_neg_cancel, T_zero]

private noncomputable def atOne : R →+* ℤ := eval₂ (RingHom.id ℤ) (1 : ℤˣ)

private theorem atOne_invert (x : R) : atOne (invert x) = atOne x := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => simp [hx, hy]
  | C_mul_T n c => simp [atOne, LaurentPolynomial.eval₂_T]

private theorem atOne_norm (x y z : R) :
    atOne (norm x y z) = atOne x ^ 2 + atOne y ^ 2 + 2 * atOne z ^ 2 := by
  have hs : atOne s = 2 := by simp [s, atOne, LaurentPolynomial.eval₂_T]
  simp only [norm, map_add, map_mul, scalar, atOne_invert, hs]
  ring

private theorem atOne_toLaurent (p : ℤ[X]) : atOne (toLaurent p) = p.eval 1 := by
  simp [atOne, LaurentPolynomial.eval₂_toLaurent]

private noncomputable def gap : ℤ[X] := X - Polynomial.C 1

private theorem gap_ne : gap ≠ 0 := Polynomial.X_sub_C_ne_zero 1

private theorem degree_le_of_gap_mul {q f : ℤ[X]} (e : f = gap*q) : q.natDegree ≤ f.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [e, Polynomial.natDegree_mul gap_ne hq]
    omega

private theorem degree_lt_of_gap_mul {q f : ℤ[X]} (e : f = gap*q) (hq : q ≠ 0) :
    q.natDegree < f.natDegree := by
  rw [e, Polynomial.natDegree_mul gap_ne hq, show gap.natDegree = 1 from Polynomial.natDegree_X_sub_C 1]
  omega

private theorem polynomial_anisotropic : ∀ (k : ℕ) (x y z : ℤ[X]),
    x.natDegree + y.natDegree + z.natDegree = k →
    norm (toLaurent x) (toLaurent y) (toLaurent z) = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x y z hdeg hnorm
    by_contra hn
    have e := congrArg atOne hnorm
    rw [map_zero, atOne_norm, atOne_toLaurent, atOne_toLaurent, atOne_toLaurent] at e
    have hx2 : (x.eval 1)^2 = 0 := by nlinarith [sq_nonneg (y.eval 1), sq_nonneg (z.eval 1)]
    have hy2 : (y.eval 1)^2 = 0 := by nlinarith [sq_nonneg (x.eval 1), sq_nonneg (z.eval 1)]
    have hz2 : (z.eval 1)^2 = 0 := by nlinarith [sq_nonneg (x.eval 1), sq_nonneg (y.eval 1)]
    obtain ⟨u, hu⟩ : gap ∣ x := Polynomial.dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp hx2)
    obtain ⟨v, hv⟩ : gap ∣ y := Polynomial.dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp hy2)
    obtain ⟨w, hw⟩ : gap ∣ z := Polynomial.dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp hz2)
    have hsmall : u.natDegree + v.natDegree + w.natDegree < k := by
      have eu := degree_le_of_gap_mul hu
      have ev := degree_le_of_gap_mul hv
      have ew := degree_le_of_gap_mul hw
      by_cases hu0 : u = 0
      · by_cases hv0 : v = 0
        · have hw0 : w ≠ 0 := fun he => hn (by simp [hu, hv, hw, hu0, hv0, he])
          have e := degree_lt_of_gap_mul hw hw0
          omega
        · have e := degree_lt_of_gap_mul hv hv0
          omega
      · have e := degree_lt_of_gap_mul hu hu0
        omega
    have hscaled : scalar (toLaurent gap) * norm (toLaurent u) (toLaurent v) (toLaurent w) = 0 := by
      simpa only [hu, hv, hw, map_mul, norm_scale] using hnorm
    have hgap : toLaurent gap ≠ 0 := fun h => gap_ne
      (Polynomial.toLaurent_injective (h.trans (map_zero toLaurent).symm))
    have hnorm' := (mul_eq_zero.mp hscaled).resolve_left (scalar_ne_zero hgap)
    obtain ⟨hu0,hv0,hw0⟩ := ih _ hsmall u v w rfl hnorm'
    exact hn (by simp [hu,hv,hw,hu0,hv0,hw0])

private theorem clear_at_least (x : R) : ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
    ∃ p : ℤ[X], toLaurent p = x * T m := by
  obtain ⟨n,p,hp⟩ := exists_T_pow x
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨p * X^j, by rw [map_mul, hp, Polynomial.toLaurent_X_pow, mul_assoc, ← T_add, Nat.cast_add]⟩

/-- The diagonal form with entries `1, 1, t+t⁻¹` is anisotropic on
integral Laurent vectors. -/
theorem anisotropic {x y z : R} (h : norm x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨n,hx⟩ := clear_at_least x
  obtain ⟨m,hy⟩ := clear_at_least y
  obtain ⟨k,hz⟩ := clear_at_least z
  let j := n + m + k
  obtain ⟨a,ha⟩ := hx j (by dsimp [j]; omega)
  obtain ⟨b,hb⟩ := hy j (by dsimp [j]; omega)
  obtain ⟨c,hc⟩ := hz j (by dsimp [j]; omega)
  have he : norm (toLaurent a) (toLaurent b) (toLaurent c) = 0 := by
    rw [ha,hb,hc,mul_comm x,mul_comm y,mul_comm z,norm_scale,scalar_T,one_mul,h]
  obtain ⟨ea,eb,ec⟩ := polynomial_anisotropic _ a b c rfl he
  have hn : (T (j : ℤ) : R) ≠ 0 := (isUnit_T _).ne_zero
  have eq (w : R) (p : ℤ[X]) (hp : p = 0) (e : toLaurent p = w * T (j : ℤ)) : w = 0 := by
    rw [hp, map_zero, eq_comm] at e
    exact (mul_eq_zero.mp e).resolve_right hn
  exact ⟨eq x a ea ha, eq y b eb hb, eq z c ec hc⟩

end Burau4.LaurentNorm
