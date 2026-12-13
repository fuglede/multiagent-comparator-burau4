import Proofs.CompassBlocks

/-! First-order data for unbounded runs. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def linear (A : PM) : ZM := fun i j => (A i j).coeff 1

theorem const_apply (A : PM) (i j : Fin 3) : const A i j = (A i j).coeff 0 :=
  (coeff_zero_eq_eval_zero _).symm

theorem linear_add (A B : PM) : linear (A+B) = linear A + linear B :=
  Matrix.ext fun _ _ => coeff_add _ _ _

private theorem lin_mul (a b : ℤ[X]) :
    (a*b).coeff 1 = a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
  rw [coeff_mul,show Finset.antidiagonal 1 = ({(1,0),(0,1)} : Finset (ℕ × ℕ)) by decide]
  simp

theorem linear_mul (A B : PM) :
    linear (A*B) = linear A * const B + const A * linear B := by
  apply Matrix.ext
  intro i j
  simp only [linear,Matrix.mul_apply,Fin.sum_univ_three,coeff_add,lin_mul,
    Matrix.add_apply,const_apply]
  ring

theorem linear_X (A : PM) : linear ((X : ℤ[X]) • A) = const A := by
  apply Matrix.ext
  intro i j
  rw [const_apply]
  exact coeff_X_mul _ 0

theorem factor {A : PM} (ha : const A = 0) :
    ∃ B, A = (X : ℤ[X]) • B ∧ const B = linear A := by
  have hh (i j : Fin 3) : ∃ f, A i j = X*f := by
    apply X_dvd_iff.mpr
    rw [← const_apply,ha]
    rfl
  choose f hf using hh
  let B : PM := f
  have h : A = (X : ℤ[X]) • B := Matrix.ext hf
  exact ⟨B,h,by rw [h,linear_X]⟩

theorem repeat_data {n : ℕ} (hn : 2 ≤ n) :
    const (run (n+3)) = const (run n) ∧ linear (run (n+3)) = linear (run n) := by
  have he : ((-X)^n : ℤ[X]) • delta X =
      ((-1 : ℤ[X])^n) • ((X^n : ℤ[X]) • delta X) := by
    rw [← mul_smul,← mul_pow,neg_one_mul]
  rw [run,map_add,linear_add,add_eq_left,add_eq_left]
  constructor
  · rw [he,← mul_smul]
    change Matrix.map _ (evalRingHom 0) = _
    apply Matrix.ext
    intro i j
    simp [zero_pow (show n ≠ 0 by omega)]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,mul_smul,neg_sq,pow_two,mul_smul,linear_X,← pow_one (X : ℤ[X]),const_smul]
    simp


/-- Four types suffice for multiplying a single run, or for multiplying
a pair whose second run is 2 modulo 3. -/
def kind (n : ℕ) : Fin 4 :=
  if n = 0 then 0 else if n % 3 = 1 then 1 else if n % 3 = 2 then 2 else 3

def headM : Fin 4 → ZM :=
  ![!![-1,0,0;1,0,0;0,1,0],!![1,0,0;-1,0,0;0,0,0],
    !![0,0,0;0,0,0;1,0,0],!![-1,0,0;1,0,0;-1,0,0]]

def tailM : Fin 4 → ZM :=
  ![!![0,0,0;0,0,0;0,0,0],!![1,0,0;-1,0,0;1,0,0],
    !![-1,0,0;1,0,0;0,0,0],!![0,0,0;0,0,0;-1,0,0]]

def nextTwo : ZM := !![-1,-1,-1;1,1,1;0,0,0]

def Data (n : ℕ) : Prop :=
  const (run n) = headM (kind n) ∧ linear (run n) * headM 2 = tailM (kind n) ∧
  (kind n = 2 → linear (run n) = nextTwo)

theorem data_zero : Data 0 := by
  refine ⟨?_,?_,fun h => False.elim ((by decide : kind 0 ≠ 2) h)⟩
  all_goals
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [const_apply,run,linear,headM,tailM,Matrix.mul_apply,Fin.sum_univ_three,coeff_X_pow,kind]

theorem data_one : Data 1 := by
  refine ⟨?_,?_,fun h => False.elim ((by decide : kind 1 ≠ 2) h)⟩
  all_goals
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [const_apply,run,linear,headM,tailM,Matrix.mul_apply,Fin.sum_univ_three,coeff_X_pow,kind]

theorem data_two : Data 2 := by
  have hh : linear (run 2) = nextTwo := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [run,linear,nextTwo,coeff_X_pow,coeff_one]
  refine ⟨?_,by rw [hh]; decide,fun _ => hh⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [const_apply,run,headM,kind,coeff_X_pow]


theorem data_three : Data 3 := by
  have hc : const (delta X) = !![0,0,0;0,0,0;-1,-1,0] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [const_apply,delta,coeff_zero_eq_eval_zero]
  have hl : linear (delta X) * headM 2 = tailM 3 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [linear,delta,headM,tailM,Matrix.mul_apply,Fin.sum_univ_three,lin_mul,coeff_X_pow,coeff_one]
  refine ⟨?_,?_,fun h => False.elim ((by decide : kind 3 ≠ 2) h)⟩
  · rw [run,pow_zero,one_smul,map_add,data_zero.1,hc]
    decide
  · rw [run,pow_zero,one_smul,linear_add,add_mul,data_zero.2.1,hl]
    decide

theorem data_four : Data 4 := by
  have hc : const (delta X) = !![0,0,0;0,0,0;-1,-1,0] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [const_apply,delta,coeff_zero_eq_eval_zero]
  have he : const ((-X : ℤ[X]) • delta X) = 0 := by
    rw [neg_smul,map_neg,← pow_one (X : ℤ[X]),const_smul]
    simp
  have hl : linear ((-X : ℤ[X]) • delta X) = -const (delta X) := by
    rw [neg_smul,← linear_X]
    apply Matrix.ext
    intro i j
    simp [linear]
  refine ⟨?_,?_,fun h => False.elim ((by decide : kind 4 ≠ 2) h)⟩
  · rw [run,pow_one,map_add,data_one.1,he]
    decide
  · rw [run,pow_one,linear_add,add_mul,data_one.2.1,hl,hc]
    decide

theorem run_data (n : ℕ) : Data n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact data_zero
    | 1 => exact data_one
    | 2 => exact data_two
    | 3 => exact data_three
    | 4 => exact data_four
    | n+5 =>
      have h := repeat_data (n := n+2) (by omega)
      have e : kind (n+5) = kind (n+2) := by unfold kind; split_ifs <;> omega
      unfold Data
      rw [h.1,h.2,e]
      exact ih (n+2) (by omega)

end
end Burau4.Compass
