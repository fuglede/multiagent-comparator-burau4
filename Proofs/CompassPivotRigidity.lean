import Proofs.CompassPivotSpecial

/-! Determinant divisibility and the derivative at one eliminate the shear parameter. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


def controlled (A : PM) := ∃ k : ℕ, A.det ∣ (X : ℤ[X])^k

theorem controlled.mul {A B : PM} (ha : controlled A) (hb : controlled B) : controlled (A*B) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a+b,by rw [Matrix.det_mul,pow_add]; exact mul_dvd_mul ha hb⟩

theorem controlled_word (w : List Bool) : controlled (pencil w) := by
  have he := Ray.det_squared w
  rw [Matrix.det_pow,pow_two] at he
  exact ⟨_,_,he.symm⟩

theorem controlled_pull (w : List Bool) : controlled (Match.pull w) := by
  have he := congrArg Matrix.det (Match.pull_spec w)
  rw [Matrix.det_mul,Match.lift,Matrix.det_smul,Matrix.det_one,mul_one,← pow_mul] at he
  exact ⟨_,_,he.symm⟩

theorem power_of_dvd {x : ℤ[X]} {n : ℕ} (h : x ∣ X^n) (hx : eval 1 x = 1) :
    ∃ k : ℕ, x = X^k := by
  obtain ⟨k,_,ha⟩ := (dvd_prime_pow prime_X n).mp h
  obtain ⟨u,hu⟩ := ha.symm
  obtain ⟨r,_,hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hr] at hu
  rw [← hu] at hx
  simp at hx
  exact ⟨k,by rw [← hu,hx,map_one,mul_one]⟩

theorem shear_det (x y : ℤ[X]) :
    (shear x y).det = x^2 * (x+(1-X)*y) := by
  simp [shear,det_fin_three]
  ring

theorem shear_power {x y : ℤ[X]} (hd : controlled (shear x y)) (hc : cycles (shear x y)) :
    ∃ k : ℕ, x = X^k ∧ y = 0 := by
  obtain ⟨hx,hy⟩ := shear_cyclic hc
  obtain ⟨n,hn⟩ := hd
  rw [shear_det,pow_two] at hn
  obtain ⟨k,hk⟩ := power_of_dvd ((dvd_mul_right x x).trans
    ((dvd_mul_right _ _).trans hn)) hx
  obtain ⟨j,hj⟩ := power_of_dvd ((dvd_mul_left _ _).trans hn) (by simp [hx])
  have he := congrArg (fun p : ℤ[X] => eval 1 (derivative p)) hj
  simp [hk,derivative_mul,derivative_X_pow,hy] at he
  have hjk : j = k := by omega
  rw [hjk,← hk] at hj
  refine ⟨k,hk,?_⟩
  have hz : (1-X)*y = 0 := by linear_combination hj
  exact (mul_eq_zero.mp hz).resolve_left (by
    intro h; have := congrArg (eval (0 : ℤ)) h; simp at this)

theorem rigidity {A : PM} (hp : Commute projector A) (hq : Commute qLine A)
    (hd : controlled A) (hc : cycles A) : ∃ k, A = scalar k := by
  have he := centralizer hp hq
  rw [he] at hd hc
  obtain ⟨k,hk,hz⟩ := shear_power hd hc
  refine ⟨k,?_⟩
  rw [he,hk,hz]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [scalar,shear]

end
end Burau4.Compass.Pivot
