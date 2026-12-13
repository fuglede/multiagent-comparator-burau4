import Proofs.CompassSlope

/-! A rank-one approximation to an arbitrarily long P run. The two
endpoint flags select a coordinate or the eigenline of P. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def disc : ℤ[X] := 1-X+X^2
def projector : PM := !![1,1,X; -X,-X,-X^2; X,X,X^2]

theorem proj_left : projector * step X true = -projector := by
  simp [projector,step]; (repeat' apply And.intro) <;> ring

theorem proj_right : step X true * projector = -projector := by
  simp [projector,step]; (repeat' apply And.intro) <;> ring

theorem proj_square : projector * projector = disc • projector := by
  simp [projector,disc]; (repeat' apply And.intro) <;> ring

theorem proj_cut (A B : PM) :
    (A * projector * B) 0 0 = (A * projector) 0 0 * (projector * B) 0 0 := by
  simp [Matrix.mul_apply,Fin.sum_univ_three,projector]
  ring

def edge (a : Bool) : PM := if a then 1 else projector

def bridge (a b : Bool) (l : List Bool) : ℤ[X] :=
  (edge a * pencil l * edge b) 0 0

@[simp] theorem bridge_corner (l : List Bool) :
    bridge true true l = pencil l 0 0 := by simp [bridge,edge]

theorem bridge_left (b : Bool) (l : List Bool) :
    bridge false b (true::l) = -bridge false b l := by
  cases b <;> simp [bridge,pencil_cons,edge,← mul_assoc,proj_left]

theorem bridge_right (a : Bool) (l : List Bool) :
    bridge a false (l++[true]) = -bridge a false l := by
  cases a <;> simp [bridge,pencil_append,pencil_cons,show pencil [] = 1 from rfl,edge,mul_assoc,proj_right]

/-- On the complementary plane, and with second coordinate in (X),
each further P divides out an X while preserving both conditions. -/
private theorem divide (B : PM) {j : Fin 3} (hp : projector * B = 0)
    (hx : X ∣ B 1 j) (n : ℕ) (i : Fin 3) : X^n ∣ (step (X : ℤ[X]) true ^ n * B) i j := by
  have hv (A : PM) (h : projector * A = 0) : A 0 j + A 1 j + X * A 2 j = 0 := by
    simpa [projector,Matrix.mul_apply,Fin.sum_univ_three] using congrArg (fun Z : PM => Z 0 j) h
  suffices hh : (∀ i, X^n ∣ (step (X : ℤ[X]) true ^ n * B) i j) ∧
      X^(n+1) ∣ (step (X : ℤ[X]) true ^ n * B) 1 j ∧ projector * (step (X : ℤ[X]) true ^ n * B) = 0 from hh.1 i
  induction n with
  | zero => simp [hx,hp]
  | succ n ih =>
    rw [pow_succ' (step (X : ℤ[X]) true),mul_assoc]
    generalize step (X : ℤ[X]) true ^ n * B = A at ih ⊢
    obtain ⟨hb,hc,h⟩ := ih
    have e := hv A h
    have he : X^(n+1) ∣ X * A 2 j := by rw [pow_succ']; exact mul_dvd_mul_left _ (hb _)
    have ha : X^(n+1) ∣ A 0 j := by
      rw [show A 0 j = -(A 1 j + X * A 2 j) by linear_combination e]
      exact dvd_neg.mpr (dvd_add hc he)
    have hd : X^(n+1+1) ∣ X * A 0 j := by rw [pow_succ']; exact mul_dvd_mul_left _ ha
    refine ⟨?_,?_,by rw [← mul_assoc,proj_left,neg_mul,h,neg_zero]⟩
    · intro t
      fin_cases t <;> simp [step,Matrix.mul_apply,Fin.sum_univ_three]
      · exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hc _)) (dvd_neg.mpr he)
      · exact dvd_mul_of_dvd_right ha _
      · exact hc
    · simpa [step,Matrix.mul_apply,Fin.sum_univ_three] using hd


private theorem on_line (n : ℕ) :
    step (X : ℤ[X]) true ^ n * projector = ((-1 : ℤ[X]) ^ n) • projector := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,ih,mul_smul_comm,proj_right,pow_succ,mul_smul,neg_one_smul]

theorem divided_error (B : PM) (i j : Fin 3) (hx : X ∣ B 1 j) (n : ℕ) :
    X^n ∣ (disc • (step (X : ℤ[X]) true ^ n * B) - ((-1 : ℤ[X])^n) • (projector * B)) i j := by
  let C := disc • B - projector * B
  have hp : projector * C = 0 := by
    unfold C
    rw [mul_sub,mul_smul_comm,← mul_assoc projector projector,proj_square,smul_mul_assoc,sub_self]
  have hc : X ∣ C 1 j := by
    unfold C
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    refine dvd_sub (dvd_mul_of_dvd_right hx _) ?_
    simp only [Matrix.mul_apply,Fin.sum_univ_three]
    simp [projector]
    refine dvd_add (dvd_add (dvd_neg.mpr (dvd_mul_right _ _)) (dvd_neg.mpr (dvd_mul_right _ _))) ?_
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)) _)
  have he := divide _ hp hc n i
  unfold C at he
  rwa [mul_sub,mul_smul_comm,← mul_assoc (step _ true ^ n) projector,on_line,smul_mul_assoc] at he

end
end Burau4.Compass
