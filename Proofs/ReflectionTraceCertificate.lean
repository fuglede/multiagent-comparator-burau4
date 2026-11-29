import Proofs.ReflectionWords

/-! A coefficient arithmetic certificate for the integral odd trace test. -/
namespace Burau4.ReflectionTraceCertificate

open Matrix LaurentPolynomial ReflectionWords

abbrev Coefficients := List ℤ
abbrev Code := Matrix (Fin 3) (Fin 3) Coefficients

def add : Coefficients → Coefficients → Coefficients
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

def scale (a : ℤ) (p : Coefficients) : Coefficients := p.map (a * ·)

def multiply : Coefficients → Coefficients → Coefficients
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: multiply p q)

def trim : Coefficients → Coefficients
  | [] => []
  | a :: p =>
    match trim p with
    | [] => if a = 0 then [] else [a]
    | b :: q => a :: b :: q

def monomial (n : ℕ) : Coefficients := List.replicate n 0 ++ [1]

noncomputable def decode : Coefficients → R
  | [] => 0
  | a :: p => C a + t * decode p

private theorem decode_add (p q : Coefficients) :
    decode (add p q) = decode p + decode q := by
  induction p generalizing q with
  | nil => simp [add, decode]
  | cons a p ih =>
    cases q with
    | nil => simp [add, decode]
    | cons b q => simp [add,decode,ih,map_add,mul_add]; ring

private theorem decode_scale (a : ℤ) (p : Coefficients) :
    decode (scale a p) = C a * decode p := by
  induction p with
  | nil => simp [scale, decode]
  | cons b p ih =>
    simp only [scale, List.map_cons, decode, map_mul] at ih ⊢
    rw [ih]
    ring

private theorem decode_multiply (p q : Coefficients) :
    decode (multiply p q) = decode p * decode q := by
  induction p with
  | nil => simp [multiply, decode]
  | cons a p ih =>
    simp [multiply, decode, decode_add, decode_scale, ih]
    ring

private theorem decode_trim (p : Coefficients) : decode (trim p) = decode p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    unfold trim
    cases hp : trim p with
    | nil =>
      have hz : decode p = 0 := by simpa [hp, decode] using ih.symm
      by_cases ha : a = 0 <;> simp [decode, hz, ha]
    | cons b q =>
      rw [hp] at ih
      simp only [decode]
      rw [← ih]
      rfl

private theorem decode_monomial (n : ℕ) : decode (monomial n) = t^n := by
  induction n with
  | zero => simp [monomial, decode]
  | succ n ih =>
    simp only [monomial, List.replicate_succ, List.cons_append, decode, map_zero,
      zero_add, pow_succ']
    congr 1

/-- The three reflection matrices multiplied by the common shift (t^2). -/
def letterCode : Color → Code
  | none => !![[],[0,0,1],[];[0,0,1],[],[];[],[],[0,0,1]]
  | some false => !![[],[0,-1],[];[0,0,0,-1],[],[];[],[],[0,0,1]]
  | some true => !![[0,0,1],[],[];[],[0,1,-1,1],[-1,1,-1,1];
      [],[0,0,1,-1],[0,-1,1,-1]]

def matrixMultiply (X Y : Code) : Code := fun i j =>
  add (add (multiply (Y 0 j) (X i 0)) (multiply (Y 1 j) (X i 1)))
    (multiply (Y 2 j) (X i 2))

noncomputable def matrixDecode (X : Code) : M := fun i j => decode (X i j)

private theorem decode_matrixMultiply (X Y : Code) :
    matrixDecode (matrixMultiply X Y) = matrixDecode X * matrixDecode Y := by
  apply Matrix.ext
  intro i j
  simp [matrixDecode, matrixMultiply, decode_add, decode_multiply, Matrix.mul_apply,
    Fin.sum_univ_three, add_assoc, mul_comm]

def identityCode : Code := !![[1],[],[];[],[1],[];[],[],[1]]

private theorem decode_identity : matrixDecode identityCode = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matrixDecode, identityCode, decode]

def product : List Color → Code
  | [] => identityCode
  | c :: L => matrixMultiply (letterCode c) (product L)

def traceCode (X : Code) : Coefficients := add (add (X 0 0) (X 1 1)) (X 2 2)

private theorem decode_trace (X : Code) : decode (traceCode X) = (matrixDecode X).trace := by
  simp [traceCode, decode_add, Matrix.trace, matrixDecode, Fin.sum_univ_three, add_assoc]

private noncomputable def swapMatrix : M := !![0,1,0;1,0,0;0,0,1]
private noncomputable abbrev u : R := T (-1)
private noncomputable abbrev s : R := LaurentNorm.s
private noncomputable def planeMatrix : M :=
  !![1,0,0;0,s-1,s*(1-u);0,1-t,-(s-1)]

private theorem tu : t * u = 1 := by
  change T 1 * T (-1) = (1 : R)
  rw [← T_add]
  rfl

private theorem swapMatrix_sq : swapMatrix * swapMatrix = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_three]

set_option maxHeartbeats 1000000 in
private theorem shifted_letter (c : Color) :
    matrixDecode (letterCode c) = t^2 • (reflection c).val := by
  rcases c with _ | c
  · rw [reflection_none]
    change _ = t^2 • swapMatrix
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixDecode, letterCode, decode, swapMatrix, Matrix.smul_apply, pow_two]
  · cases c
    · rw [reflection_a, Units.val_mul, NormalizedReflectionFrame.folded,
        FreeGroup.lift_apply_of]
      change _ = t^2 • (Matrix.diagonal ![-u,-t,1] * swapMatrix)
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [matrixDecode, letterCode, decode, swapMatrix, Matrix.smul_apply,
          Matrix.diagonal_mul, pow_two]
      all_goals
        first | (solve | ring) | linear_combination t * tu | linear_combination -t * tu
    · rw [reflection_b, Units.val_mul, NormalizedReflectionFrame.folded,
        FreeGroup.lift_apply_of]
      change _ = t^2 • (swapMatrix * (swapMatrix * planeMatrix))
      rw [← Matrix.mul_assoc, swapMatrix_sq, one_mul]
      have h₂ : t^2*u = t := by linear_combination t * tu
      have h₃ : t^2*u^2 = 1 := by linear_combination (t*u+1) * tu
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [matrixDecode, letterCode, decode, planeMatrix, Matrix.smul_apply,
          show s = t+u from rfl]
      all_goals
        first | (solve | ring) | linear_combination h₂ |
          linear_combination -h₂ | linear_combination (t-1)*h₂ + h₃

private theorem shifted_product (L : List Color) :
    matrixDecode (product L) = t^(2*L.length) • (eval L).val := by
  induction L with
  | nil => simp [product, decode_identity, eval]
  | cons c L ih =>
    rw [product, decode_matrixMultiply, shifted_letter, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
    change t^(2+2*L.length) • ((reflection c).val * (eval L).val) =
      t^(2*(L.length+1)) • ((reflection c).val * (eval L).val)
    congr 2
    omega

/-- A coefficient equality certifies the original integral Laurent trace. -/
theorem eval_trace_eq_one (L : List Color)
    (h : trim (traceCode (product L)) = monomial (2*L.length)) :
    (eval L).val.trace = 1 := by
  have hd := congrArg decode h
  rw [decode_trim, decode_trace, shifted_product, Matrix.trace_smul,
    decode_monomial] at hd
  have htn : t^(2*L.length) ≠ 0 :=
    pow_ne_zero _ ((isUnit_T (R := ℤ) 1).ne_zero)
  change t^(2*L.length) * (eval L).val.trace = t^(2*L.length) at hd
  exact mul_left_cancel₀ htn (hd.trans (mul_one _).symm)

/-- A cyclically reduced odd word may be certified entirely by integer
coefficient arithmetic and the checked reflection reduction. -/
theorem unfaithful_of_certificate (L : List Color) (hodd : L.length % 2 = 1)
    (hchain : L.IsChain (· ≠ ·)) (hcyc : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b)
    (hlen : 2 ≤ L.length) (h : trim (traceCode (product L)) = monomial (2*L.length)) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 :=
  unfaithful_of_reflection_square L hchain hcyc hlen
    (square_eq_one_of_odd_trace L hodd (eval_trace_eq_one L h))

private def agree (X Y : Code) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    decide (trim (X i j) = trim (Y i j))

private theorem decode_agree {X Y : Code} (h : agree X Y = true) :
    matrixDecode X = matrixDecode Y := by
  apply Matrix.ext
  intro i j
  have h' : ∀ i j, trim (X i j) = trim (Y i j) := by
    simpa [agree] using h
  change decode (X i j) = decode (Y i j)
  simpa only [decode_trim] using congrArg decode (h' i j)

/-- A single checked coefficient multiplication. -/
def ValidStep (X : Code) (c : Color) (Y : Code) : Prop :=
  agree (matrixMultiply X (letterCode c)) Y = true

instance (X : Code) (c : Color) (Y : Code) : Decidable (ValidStep X c Y) :=
  inferInstanceAs (Decidable (agree (matrixMultiply X (letterCode c)) Y = true))

/-- A path of intermediate products can be checked one multiplication at a time. -/
inductive ProductSteps : Code → List Color → Code → Prop where
  | nil (X) : ProductSteps X [] X
  | cons {X Y Z c L} : ValidStep X c Y → ProductSteps Y L Z → ProductSteps X (c :: L) Z

private theorem decode_steps {X Z : Code} {L : List Color} (steps : ProductSteps X L Z) :
    matrixDecode X * matrixDecode (product L) = matrixDecode Z := by
  induction steps with
  | nil X => simp [product, decode_identity]
  | @cons X Y Z c L step _ ih =>
    have h := decode_agree step
    rw [decode_matrixMultiply] at h
    rw [product, decode_matrixMultiply, ← Matrix.mul_assoc, h, ih]

/-- A chain of intermediate products and its end trace certify the Laurent trace. -/
theorem eval_trace_eq_one_of_steps (L : List Color) (X : Code)
    (steps : ProductSteps identityCode L X)
    (h : trim (traceCode X) = monomial (2*L.length)) : (eval L).val.trace = 1 := by
  have hproduct := decode_steps steps
  rw [decode_identity, one_mul, shifted_product] at hproduct
  have hd := congrArg decode h
  rw [decode_trim, decode_trace, ← hproduct, Matrix.trace_smul, decode_monomial] at hd
  have htn : t^(2*L.length) ≠ 0 :=
    pow_ne_zero _ ((isUnit_T (R := ℤ) 1).ne_zero)
  change t^(2*L.length) * (eval L).val.trace = t^(2*L.length) at hd
  exact mul_left_cancel₀ htn (hd.trans (mul_one _).symm)

/-- The coefficient-product certificate for the unfaithful target. -/
theorem unfaithful_of_steps (L : List Color) (X : Code)
    (hodd : L.length % 2 = 1) (hchain : L.IsChain (· ≠ ·))
    (hcyc : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b) (hlen : 2 ≤ L.length)
    (steps : ProductSteps identityCode L X)
    (h : trim (traceCode X) = monomial (2*L.length)) : ∃ b : Braid, b ≠ 1 ∧ rho b = 1 :=
  unfaithful_of_reflection_square L hchain hcyc hlen
    (square_eq_one_of_odd_trace L hodd (eval_trace_eq_one_of_steps L X steps h))

end Burau4.ReflectionTraceCertificate
