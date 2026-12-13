import Proofs.CompassReciprocal

/-! The norm of the first column in polynomial coordinates.
The second matrix stores coefficients in reverse order. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def energy (A B : PM) : ℤ[X] :=
  X * (A 1 0 + A 2 0) * (B 1 0 + B 2 0) +
  (A 1 0 + X * A 2 0 + (1+X) * A 0 0) * (X * B 1 0 + B 2 0 + (X+1) * B 0 0) -
  (X^2+1) * A 0 0 * B 0 0

theorem energy_step (d : Bool) (A B : PM) :
    energy (step X d * A) (reflectM 1 (step X d) * B) = X * energy A B := by
  have hx : reflect 1 (X : ℤ[X]) = 1 := by
    simp
  cases d <;> simp [energy,reflectM,Matrix.mul_apply,Fin.sum_univ_three,step,
    reflect_sub,reflect_neg,reflect_one,hx] <;> ring

theorem energy_pencil (w : List Bool) :
    energy (pencil w) (reflectM w.length (pencil w)) = 2 * X^(w.length+1) := by
  induction w with
  | nil =>
    simp [pencil,energy,reflectM,reflect_one]
    ring
  | cons d w ih =>
    have hd (i j : Fin 3) : (step (X : ℤ[X]) d i j).natDegree ≤ 1 := by
      simpa [pencil] using pencil_degree [d] i j
    rw [pencil_cons,List.length_cons,add_comm w.length,
      reflectM_mul hd (pencil_degree w),energy_step,ih,add_comm 1 w.length,pow_succ _ (w.length+1)]
    ring


def planeSum (w : List Bool) := pencil w 1 0 + pencil w 2 0

def planeTwist (w : List Bool) := pencil w 1 0 + X * pencil w 2 0 + (1+X) * pencil w 0 0

theorem planeSum_degree (w : List Bool) : (planeSum w).natDegree ≤ w.length+1 :=
  (natDegree_add_le _ _).trans ((max_le (pencil_degree w 1 0) (pencil_degree w 2 0)).trans
    (Nat.le_succ _))

theorem planeTwist_degree (w : List Bool) : (planeTwist w).natDegree ≤ w.length+1 := by
  have hh : (1+X : ℤ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have he {p : ℤ[X]} (hp : p.natDegree ≤ 1) (i : Fin 3) :
      (p * pencil w i 0).natDegree ≤ w.length+1 :=
    natDegree_mul_le.trans ((Nat.add_le_add hp (pencil_degree w i 0)).trans (add_comm _ _).le)
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((pencil_degree w 1 0).trans (Nat.le_succ _))
      (he natDegree_X.le 2))) (he hh 0))

theorem column_norm (w : List Bool) :
    planeSum w * reflect (w.length+1) (planeSum w) + planeTwist w * reflect (w.length+1) (planeTwist w) -
      (X^2+1) * pencil w 0 0 * reflect w.length (pencil w 0 0) = 2 * X^(w.length+1) := by
  have hz (i : Fin 3) : reflect (w.length+1) (pencil w i 0) =
      X * reflect w.length (pencil w i 0) := by
    simpa [reflect_one,add_comm 1] using
      reflect_mul (1 : ℤ[X]) _ (F := 1) (by simp) (pencil_degree w i 0)
  have hx (i : Fin 3) : reflect (w.length+1) (X * pencil w i 0) =
      reflect w.length (pencil w i 0) := by
    simpa [add_comm 1] using reflect_mul X _ natDegree_X.le (pencil_degree w i 0)
  rw [← energy_pencil,planeSum,planeTwist,add_mul (1 : ℤ[X]),one_mul]
  simp only [reflect_add,hz,hx,energy,reflectM,Matrix.map_apply]
  ring

theorem column_total (w : List Bool) :
    eval 1 (pencil w 0 0) + eval 1 (pencil w 1 0) + eval 1 (pencil w 2 0) =
      (-1 : ℤ)^w.length := by
  induction w with
  | nil => simp [pencil]
  | cons d w ih =>
    rw [pencil_cons,List.length_cons,pow_succ,← ih]
    cases d <;> simp [Matrix.mul_apply,Fin.sum_univ_three,step] <;> ring

end
end Burau4.Compass
