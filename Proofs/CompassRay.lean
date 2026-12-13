import Proofs.CompassRunStrata

/-! Give all moving runs one independent parameter Y. Evaluation
at Y = X^(6k) recovers the original polynomial matrices, with a
power of the common denominator cleared. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

inductive Cmd
  | fixed (d : Bool)
  | grow (d : Bool) (m : ℕ)

abbrev Bi := Polynomial (ℤ[X])
abbrev BM := Matrix (Fin 3) (Fin 3) Bi

def word (k : ℕ) : List Cmd → List Bool
  | [] => []
  | .fixed d :: l => d :: word k l
  | .grow d m :: l => List.replicate (6*(k*m)) d ++ word k l

def slots : List Cmd → ℕ
  | [] => 0
  | .fixed _ :: l => slots l
  | .grow _ _ :: l => slots l + 1

def insertX : PM →+* BM := (C : ℤ[X] →+* Bi).mapMatrix

def form : List Cmd → BM
  | [] => 1
  | .fixed d :: l => insertX (step X d) * form l
  | .grow d m :: l =>
    (if d then insertX projector + (X^m : Bi) • insertX planePart
     else insertX qPlane + (X^m : Bi) • insertX qLine) * form l

theorem scalar_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (A : Matrix (Fin 3) (Fin 3) R) : f.mapMatrix (x • A) = f x • f.mapMatrix A :=
  Matrix.map_smul' _ _ _ (map_mul f)

def sample (k : ℕ) : Bi →+* ℤ[X] := evalRingHom (X^(6*k))

theorem sample_insert (k : ℕ) (A : PM) : (sample k).mapMatrix (insertX A) = A := by
  apply Matrix.ext; intro i j
  change eval (X^(6*k)) (Polynomial.C (A i j)) = A i j
  simp

theorem sample_power (k m : ℕ) : sample k (X^m) = scale6 (k*m) := by
  rw [map_pow,show sample k X = X^(6*k) from eval_X,← pow_mul,Nat.mul_assoc]
  rfl

theorem sample_form (k : ℕ) (l : List Cmd) :
    (sample k).mapMatrix (form l) = disc^slots l • pencil (word k l) := by
  induction l with
  | nil => simp [form,word,slots,pencil]
  | cons c l ih =>
    cases c with
    | fixed d =>
      rw [form,word,slots,map_mul,sample_insert,ih,pencil_cons,mul_smul_comm]
    | grow d m =>
      rw [form,word,slots,map_mul,ih,pencil_append,pow_succ,mul_smul,mul_smul_comm,
        ← smul_mul_assoc disc]
      cases d
      · simp only [Bool.false_eq_true,ite_false,map_add,scalar_map,sample_insert,
          sample_power,q_sixes]
      · simp only [ite_true,map_add,scalar_map,sample_insert,sample_power]
        rw [← split_power]
        rfl


theorem word_append (k : ℕ) (l r : List Cmd) : word k (l++r) = word k l ++ word k r := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> simp [word,ih]

theorem vanish (l : List Cmd) (i j : Fin 3)
    (h : {k | pencil (word k l) i j = 0}.Infinite) : form l i j = 0 := by
  have hi : Function.Injective fun k : ℕ => (X : ℤ[X])^(6*k) := by
    intro k t he
    have := congrArg natDegree he
    simp only [natDegree_X_pow] at this
    omega
  apply Polynomial.eq_of_infinite_eval_eq
  apply (h.image hi.injOn).mono
  rintro _ ⟨k,hk,rfl⟩
  change pencil (word k l) i j = 0 at hk
  change (sample k).mapMatrix (form l) i j = eval (X^(6*k)) 0
  rw [sample_form,Matrix.smul_apply,hk,smul_zero,eval_zero]

def freeze : Bi →+* ℤ[X] := mapRingHom (evalRingHom (-1))

def signed : PM →+* PM := (Polynomial.C : ℤ →+* ℤ[X]).mapMatrix.comp mark

theorem freeze_insert (A : PM) : freeze.mapMatrix (insertX A) = signed A := by
  apply Matrix.ext; intro i j
  exact Polynomial.map_C (evalRingHom (-1))

theorem freeze_X : freeze X = X := map_X _

theorem signed_step (d : Bool) : signed (step X d) = step (-1) d := by
  rw [signed,RingHom.comp_apply,mark_step]
  apply Matrix.ext; intro i j
  cases d <;> fin_cases i <;> fin_cases j <;> simp [step,RingHom.mapMatrix_apply]

end
end Burau4.Compass.Ray
