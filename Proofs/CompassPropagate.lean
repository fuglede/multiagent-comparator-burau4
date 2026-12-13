import Proofs.CompassBridge

/-! A common divisor of an incoming row persists in the error
term. This prevents a long chain of gaps from requiring larger and
larger separations. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def low (a b : Bool) (l : List Bool) := (bridge a b l).natTrailingDegree

theorem low_dvd (a b : Bool) (l : List Bool) :
    X ^ low a b l ∣ bridge a b l :=
  X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h

def Row (a : Bool) (l : List Bool) (d : ℕ) : Prop :=
  ∀ i, X^d ∣ (edge a * pencil l) 0 i

theorem row_zero (a : Bool) (l : List Bool) : Row a l 0 := by simp [Row]

theorem cancel_disc {k : ℕ} {p : ℤ[X]} (h : X^k ∣ disc * p) : X^k ∣ p := by
  have hc : IsCoprime X disc := ⟨1-X,1,by unfold disc; ring⟩
  exact hc.pow_left.dvd_of_dvd_mul_left h

private theorem cut_entry (A B : PM) (j : Fin 3) :
    (A * projector * B) 0 j = (A * projector) 0 0 * (projector * B) 0 j := by
  simp [Matrix.mul_apply,Fin.sum_univ_three,projector]
  ring

def join (l : List Bool) (n : ℕ) (r : List Bool) := l ++ List.replicate n true ++ r

variable {a : Bool} {l : List Bool} {d : ℕ}

theorem Row.error (h : Row a l d) (n : ℕ) (B : PM) (j : Fin 3) (hx : X ∣ B 1 j) :
    X^(d+n) ∣ disc * (edge a * pencil l * (step (X : ℤ[X]) true ^ n * B)) 0 j -
      (-1)^n * (bridge a false l * (projector * B) 0 j) := by
  let A := edge a * pencil l
  have he : X ^ (d+n) ∣ (A * (disc • (step (X : ℤ[X]) true ^ n * B) -
      ((-1 : ℤ[X])^n) • (projector * B))) 0 j := by
    rw [Matrix.mul_apply,pow_add]
    exact Finset.dvd_sum fun i _ => mul_dvd_mul (h i) (divided_error _ i j hx n)
  rw [mul_sub,mul_smul_comm,mul_smul_comm,← mul_assoc A projector B,Matrix.sub_apply,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,cut_entry] at he
  exact he

theorem Row.propagate (h : Row a l d) {n : ℕ} {r : List Bool} (hr : r ≠ [])
    (hn : low a false l ≤ d+n) : Row a (join l n r) (low a false l) := by
  intro i
  have hx : X ∣ pencil r 1 i := by
    cases r with
    | nil => contradiction
    | cons b r =>
      rw [pencil_cons]
      cases b <;> simp [step,Matrix.mul_apply,Fin.sum_univ_three]
  have he := dvd_trans (pow_dvd_pow X hn) (h.error n _ i hx)
  have hh := (dvd_sub_left (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (low_dvd a false l) _) _)).mp he
  simpa [join,pencil,mul_assoc] using cancel_disc hh

theorem Row.compare_gap (h : Row a l d) (n : ℕ) (b : Bool) (r : List Bool) :
    X^(d+n) ∣ disc * bridge a b (join l n r) - (-1)^n * (bridge a false l * bridge false b r) := by
  have hx : X ∣ (pencil r * edge b) 1 0 := by
    cases r with
    | nil => cases b <;> simp [pencil,edge,projector]
    | cons c r =>
      rw [pencil_cons,mul_assoc]
      cases c <;> simp [step,Matrix.mul_apply,Fin.sum_univ_three]
  simpa [bridge,show edge false = projector from rfl,join,pencil,mul_assoc] using h.error n _ 0 hx

end
end Burau4.Compass
