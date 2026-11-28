import Proofs.LaurentNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing

/-! A square-zero perturbation of the identity cannot preserve an anisotropic
Hermitian form. The argument compares the perturbation and its inverse. -/
namespace Burau4.MatrixAnisotropyBridge

variable {K : Type*} [CommRing K]

/-- The transpose after applying the chosen coefficient automorphism. -/
def adj (σ : K ≃+* K) (A : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K := (A.map σ).transpose

@[simp] theorem adj_one (σ : K ≃+* K) : adj σ 1 = 1 := by
  simp [adj]

@[simp] theorem adj_add (σ : K ≃+* K) (A B : Matrix (Fin 3) (Fin 3) K) :
    adj σ (A+B) = adj σ A + adj σ B := by
  ext i j
  simp [adj]

@[simp] theorem adj_sub (σ : K ≃+* K) (A B : Matrix (Fin 3) (Fin 3) K) :
    adj σ (A-B) = adj σ A - adj σ B := by
  ext i j
  simp [adj]

@[simp] theorem adj_mul (σ : K ≃+* K) (A B : Matrix (Fin 3) (Fin 3) K) :
    adj σ (A*B) = adj σ B * adj σ A := by
  simp [adj, Matrix.map_mul, Matrix.transpose_mul]

private theorem isotropic_square_zero [IsDomain K]
    (hTwo : (2 : K) ≠ 0) (σ : K ≃+* K) (J N : Matrix (Fin 3) (Fin 3) K)
    (hN : N ^ 2 = 0) (hpres : adj σ (1+N) * J * (1+N) = J) :
    adj σ N * J * N = 0 := by
  have hprod : (1+N)*(1-N) = 1 := by
    calc
      _ = 1 - N ^ 2 := by noncomm_ring
      _ = _ := by rw [hN, sub_zero]
  have hpresInv : adj σ (1-N) * J * (1-N) = J := by
    calc
      _ = adj σ (1-N) * (adj σ (1+N) * J * (1+N)) * (1-N) := by rw [hpres]
      _ = adj σ ((1+N)*(1-N)) * J * ((1+N)*(1-N)) := by
        simp only [adj_mul, mul_assoc]
      _ = _ := by rw [hprod, adj_one, one_mul, mul_one]
  simp only [adj_add, adj_one] at hpres
  simp only [adj_sub, adj_one] at hpresInv
  let Z := adj σ N * J * N
  have hdouble : Z+Z = 0 := by
    calc
      _ = ((1+adj σ N)*J*(1+N) - J) + ((1-adj σ N)*J*(1-N) - J) := by
        dsimp [Z]
        noncomm_ring
      _ = _ := by rw [hpres, hpresInv, sub_self, add_zero]
  ext i j
  have hi := congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A i j) hdouble
  change Z i j + Z i j = 0 at hi
  have hprod' : 2 * Z i j = 0 := by rwa [two_mul]
  exact (mul_eq_zero.mp hprod').resolve_left hTwo

/-- A square-zero perturbation of the identity is trivial if it preserves
an anisotropic diagonal form. -/
theorem eq_one_of_sub_one_sq_eq_zero [IsDomain K]
    (hTwo : (2 : K) ≠ 0) (σ : K ≃+* K) (weights : Fin 3 → K) (G : Matrix (Fin 3) (Fin 3) K)
    (haniso : ∀ v : Fin 3 → K,
      (∑ i, σ (v i) * weights i * v i) = 0 → v = 0)
    (hpres : adj σ G * Matrix.diagonal weights * G = Matrix.diagonal weights)
    (hN : (G - 1) ^ 2 = 0) : G = 1 := by
  let J := Matrix.diagonal weights
  let N := G - 1
  have he : 1+N = G := by dsimp [N]; abel
  have hpresN : adj σ (1+N) * J * (1+N) = J := by
    rw [he]
    exact hpres
  have hzero := isotropic_square_zero hTwo σ J N hN hpresN
  have hn : N = 0 := by
    ext i j
    apply congrFun (haniso (fun k => N k j) _) i
    have hj := congrArg (fun A : Matrix (Fin 3) (Fin 3) K => A j j) hzero
    change ((adj σ N * J) * N) j j = 0 at hj
    rw [Matrix.mul_apply] at hj
    simpa only [J, Matrix.mul_diagonal, adj, Matrix.transpose_apply, Matrix.map_apply] using hj
  exact sub_eq_zero.mp hn

private theorem laurent_anisotropic_vec (v : Fin 3 → R)
    (hv : (∑ i, LaurentPolynomial.invert (v i) * ![1, 1, LaurentNorm.s] i * v i) = 0) :
    v = 0 := by
  have hz : LaurentNorm.norm (v 0) (v 1) (v 2) = 0 := by
    simpa [LaurentNorm.norm, LaurentNorm.scalar, Fin.sum_univ_three, mul_comm, mul_left_comm,
      mul_assoc] using hv
  obtain ⟨hx, hy, hz⟩ := LaurentNorm.anisotropic hz
  funext i
  fin_cases i <;> simp [hx, hy, hz]

/-- A square-zero perturbation of the identity preserving the integral
Laurent diagonal form equals the identity. -/
theorem laurent_eq_one_of_sub_one_sq_eq_zero (G : M)
    (hpres : adj LaurentPolynomial.invert.toRingEquiv G *
        Matrix.diagonal ![1, 1, LaurentNorm.s] * G = Matrix.diagonal ![1, 1, LaurentNorm.s])
    (hN : (G - 1) ^ 2 = 0) : G = 1 := by
  have hTwo : (2 : R) ≠ 0 := by
    intro h
    have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
    have e' : (2 : ℤ) = 0 := by simpa only [map_ofNat, map_zero] using e
    norm_num at e'
  exact eq_one_of_sub_one_sq_eq_zero hTwo LaurentPolynomial.invert.toRingEquiv
    ![1, 1, LaurentNorm.s] G laurent_anisotropic_vec hpres hN

/-- An isometry whose square differs from the identity by a square-zero
term is an involution for the integral Laurent diagonal form. -/
theorem laurent_sq_eq_one_of_sq_sub_one_sq_eq_zero (G : M)
    (hpres : adj LaurentPolynomial.invert.toRingEquiv G *
        Matrix.diagonal ![1, 1, LaurentNorm.s] * G = Matrix.diagonal ![1, 1, LaurentNorm.s])
    (hN : (G ^ 2 - 1) ^ 2 = 0) : G ^ 2 = 1 := by
  let σ : R ≃+* R := LaurentPolynomial.invert.toRingEquiv
  let J := Matrix.diagonal ![1, 1, LaurentNorm.s]
  have hpresSq : adj σ (G ^ 2) * J * G ^ 2 = J := by
    rw [pow_two]
    calc
      _ = adj σ G * (adj σ G * J * G) * G := by simp only [adj_mul, mul_assoc]
      _ = _ := by rw [show adj σ G * J * G = J from hpres, show adj σ G * J * G = J from hpres]
  exact laurent_eq_one_of_sub_one_sq_eq_zero (G ^ 2) hpresSq hN

end Burau4.MatrixAnisotropyBridge
