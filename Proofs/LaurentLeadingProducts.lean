import Proofs.SignedUnitWords
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-! Leading Laurent matrices with different frames at the two ends of a block. -/

namespace Burau4.LaurentLeadingProducts

open Polynomial

abbrev P := Matrix (Fin 3) (Fin 3) (Polynomial ℤ)
abbrev Z := Matrix (Fin 3) (Fin 3) ℤ

noncomputable def embed : P →+* M :=
  (Polynomial.toLaurent : Polynomial ℤ →+* R).mapMatrix

noncomputable def constant : P →+* Z :=
  (Polynomial.evalRingHom (0 : ℤ)).mapMatrix

theorem embed_injective : Function.Injective embed := by
  intro p q h
  apply Matrix.ext
  intro i j
  exact Polynomial.toLaurent_injective (congrFun (congrFun h i) j)

private theorem embed_smul (scalar : Polynomial ℤ) (p : P) :
    embed (scalar • p) = scalar.toLaurent • embed p := by
  ext i j
  simp [embed, smul_eq_mul]

/-- The Laurent scalar removed from a block is a nonnegative-degree
monomial times a regular polynomial. The frames need only be integral. -/
def Normalizes (source target raw : M) (order : ℕ)
    (scalar : Polynomial ℤ) (p : P) : Prop :=
  embed p * source = ((X ^ order * scalar).toLaurent : R) • (target * raw)

theorem Normalizes.mul {source middle target raw₁ raw₂ : M}
    {d₁ d₂ : ℕ} {c₁ c₂ : Polynomial ℤ} {p₁ p₂ : P}
    (outer : Normalizes middle target raw₂ d₂ c₂ p₂)
    (inner : Normalizes source middle raw₁ d₁ c₁ p₁) :
    Normalizes source target (raw₂*raw₁) (d₂+d₁) (c₂*c₁) (p₂*p₁) := by
  unfold Normalizes at *
  rw [map_mul, mul_assoc, inner, Matrix.mul_smul, ← mul_assoc, outer,
    Matrix.smul_mul, smul_smul, mul_assoc, ← map_mul]
  congr 1
  apply congrArg (Polynomial.toLaurent : Polynomial ℤ →+* R)
  rw [pow_add]
  ring

theorem Normalizes.ne_one {frame raw : M} {order : ℕ}
    {scalar : Polynomial ℤ} {p : P}
    (h : Normalizes frame frame raw order scalar p) (hframe : frame.det ≠ 0)
    (horder : 0 < order) (hlead : constant p ≠ 0) :
    raw ≠ 1 := by
  intro hid
  unfold Normalizes at h
  have hscalar : embed p * frame = (((X^order*scalar).toLaurent : R) • (1 : M)) * frame := by
    simpa only [hid, mul_one, Matrix.smul_mul, one_mul] using h
  have hcancel := congrArg (fun A : M => A * frame.adjugate) hscalar
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one] at hcancel
  have hembed := smul_right_injective M hframe hcancel
  have hp : p = (X ^ order * scalar) • (1 : P) := by
    apply embed_injective
    rw [embed_smul, map_one]
    exact hembed
  apply hlead
  rw [hp]
  ext i j
  simp [constant, smul_eq_mul, zero_pow horder.ne']

/-- The same certificate detects a product at infinity after inverting
the Laurent parameter entrywise. -/
theorem Normalizes.ne_one_invert {frame raw : M} {order : ℕ}
    {scalar : Polynomial ℤ} {p : P}
    (h : Normalizes frame frame (raw.map LaurentPolynomial.invert) order scalar p)
    (hframe : frame.det ≠ 0) (horder : 0 < order) (hlead : constant p ≠ 0) :
    raw ≠ 1 := by
  intro hid
  apply h.ne_one hframe horder hlead
  simp [hid]

open CubePingPong in
/-- Apply a closed leading-matrix calculation at infinity directly to
a list of cyclically alternating folding syllables. -/
theorem rho_signedSyllables_ne_one_at_infinity (x : SignedSyllable)
    (xs : List SignedSyllable)
    (ha : ((x :: xs) ++ [x]).IsChain (fun a b => a.generator ≠ b.generator))
    {frame : M} {order : ℕ} {scalar : Polynomial ℤ} {p : P}
    (h : Normalizes frame frame
      (((signedSyllableTurns x xs x).map signedBlockMatrix).prod.map LaurentPolynomial.invert)
      order scalar p)
    (hframe : frame.det ≠ 0) (horder : 0 < order) (hlead : constant p ≠ 0) :
    rho (foldFree (signedSyllableWord (x :: xs))) ≠ 1 := by
  rw [ne_eq, rho_signedSyllables_eq_one_iff x xs ha]
  exact h.ne_one_invert hframe horder hlead

end Burau4.LaurentLeadingProducts
