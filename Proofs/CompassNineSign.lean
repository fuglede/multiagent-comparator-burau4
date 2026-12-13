import Proofs.CompassNineLimit

/-! First-order interpolation at minus one. For a product of fixed
words and variable six-step blocks it suffices to check k = 0,1. -/
namespace Burau4.Compass.Nine
open Polynomial
noncomputable section

def slopeM (A : PM) : ZM := A.map slope

theorem slopeM_mul (A B : PM) :
    slopeM (A*B) = slopeM A * mark B + mark A * slopeM B := by
  apply Matrix.ext; intro i j
  simp [slopeM,mark,Matrix.mul_apply,Fin.sum_univ_three,slope,derivative_mul]
  ring

def evolves (u : ℕ → PM) : Prop :=
  ∀ k, mark (u k) = mark (u 0) ∧
    slopeM (u (k+1)) - slopeM (u k) = slopeM (u 1) - slopeM (u 0)

theorem constant (A : PM) : evolves (fun _ => A) := fun _ => ⟨rfl,rfl⟩

theorem power (A : PM) (h : mark A = 1) : evolves (fun k => A^k) := by
  intro k
  dsimp only
  constructor
  · simp [h]
  · have he : slopeM 1 = 0 := by
      apply Matrix.ext; intro i j
      by_cases hh : i = j <;> simp [slopeM,slope,hh]
    rw [pow_one,pow_zero,pow_succ,slopeM_mul,he,map_pow,h,one_pow,mul_one,one_mul]
    abel

variable {u v : ℕ → PM}

theorem evolves.mul (hu : evolves u) (hv : evolves v) : evolves (fun k => u k * v k) := by
  intro k
  dsimp only
  constructor
  · rw [map_mul,map_mul,(hu k).1,(hv k).1]
  · simp only [slopeM_mul,(hu (k+1)).1,(hv (k+1)).1,(hu k).1,(hv k).1,(hu 1).1,(hv 1).1]
    have ha := congrArg (· * mark (v 0)) (hu k).2
    have hb := congrArg (mark (u 0) * ·) (hv k).2
    rw [sub_mul,sub_mul] at ha
    rw [mul_sub,mul_sub] at hb
    rw [add_sub_add_comm,ha,hb,add_sub_add_comm]

def same (A B : PM) := mark A = mark B ∧ slopeM A = slopeM B

theorem interpolate (hu : evolves u) (hv : evolves v)
    (h : same (u 0) (v 0)) (g : same (u 1) (v 1)) (k : ℕ) : same (u k) (v k) := by
  refine ⟨(hu k).1.trans (h.1.trans (hv k).1.symm),?_⟩
  induction k with
  | zero => exact h.2
  | succ k ih =>
    have he := (hu k).2
    rw [ih,g.2,h.2,← (hv k).2] at he
    exact sub_left_inj.mp he

theorem evolves_six (d : Bool) : evolves (fun k => pencil (List.replicate (6*k) d)) := by
  have he : mark (step X d ^ 6) = 1 := by rw [map_pow,mark_step]; cases d <;> decide +kernel
  simpa only [pencil,List.map_replicate,List.prod_replicate,pow_mul] using power _ he

end
end Burau4.Compass.Nine
