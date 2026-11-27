import Statement.Modular
import Mathlib.Tactic.FinCases

namespace Burau4
namespace ModularWitnesses

open Matrix LaurentPolynomial Gen

private inductive Letter
  | p1 | p2 | p3 | n1 | n2 | n3
  deriving DecidableEq

open Letter

private def Letter.inverse : Letter → Letter
  | p1 => n1 | p2 => n2 | p3 => n3
  | n1 => p1 | n2 => p2 | n3 => p3

private def Letter.toBraid : Letter → Braid
  | p1 => sigma s1 | p2 => sigma s2 | p3 => sigma s3
  | n1 => (sigma s1)⁻¹ | n2 => (sigma s2)⁻¹ | n3 => (sigma s3)⁻¹

private def braidWord : List Letter → Braid
  | [] => 1
  | letter :: tail => letter.toBraid * braidWord tail

private def reverseInverse (w : List Letter) : List Letter := w.reverse.map Letter.inverse

private def commutator (a b : List Letter) : List Letter := a ++ b ++ reverseInverse a ++ reverseInverse b

private def x : List Letter := [p1, p2, p3]
private def y : List Letter := x ++ [p1]

private def modTwoWord : List Letter := (List.replicate 4 (commutator x (y ++ x ++ y))).flatten

-- Cooper–Long (1998), p. 132, as a word in x and y.
private def modThreeWord : List Letter :=
  let xi := reverseInverse x
  let yi := reverseInverse y
  List.flatten [xi, yi, xi, y, x, yi, x, y, x, yi, x, yi, xi, y, x, y, xi, yi, xi, yi, xi, y, x, yi, xi, yi,
    xi, y, x, yi, x, y, x, yi, x, yi, xi, y, x, y, x, yi, xi, yi, x, y, x, yi, xi, yi, xi, y, x,
    yi, x, y, x, yi, x, yi, xi, y, x, y, x, yi, xi, yi, x, y, x, yi]

-- Gibson–Williamson–Yacobi, §5, positive Artin part of the length-54 witness.
private def modFivePositive : List Letter :=
  [p1, p3, p1, p3, p1, p3, p2, p2, p1, p3, p3, p2, p2, p1, p3, p3, p2, p2, p2, p1, p3, p1, p3,
    p2, p1, p2, p1, p3, p1, p3, p2, p1, p2, p1, p3, p1, p3, p2, p2, p2, p1, p3, p3, p2, p2, p1,
    p3, p3, p2, p2, p1, p3, p1, p3, p1, p2, p3, p2, p1, p1, p3, p2, p1, p2, p1, p3, p1, p3, p2,
    p1, p2, p1, p3, p1, p3, p2, p2, p1, p3, p2, p2, p1, p3, p2, p2, p2, p1, p3, p3, p2, p2, p1,
    p3, p3, p2, p2, p1, p3, p1, p2, p3, p2, p1, p1, p3, p2, p1, p2, p1, p3, p1, p3, p2, p1, p2,
    p1, p3, p1, p2, p3, p2, p1, p1, p3, p2, p2, p1, p3, p3, p2, p2, p1, p3, p3, p2, p2, p2, p1,
    p3, p2, p2, p1, p3, p1, p2, p3, p2, p2, p1, p3, p1, p2, p3, p2, p2, p1, p3, p1, p2, p3, p2,
    p1]

private def delta : List Letter := [p1, p2, p1, p3, p2, p1]

private def modFiveWord : List Letter :=
  (List.replicate 27 (reverseInverse delta)).flatten ++ modFivePositive

private abbrev Terms (S : Type) := List (ℤ × S)
private abbrev Row (S : Type) := Terms S × Terms S × Terms S

section Terms
variable {S : Type} [CommRing S] [DecidableEq S]

private noncomputable def denote (terms : Terms S) : LaurentPolynomial S :=
  (terms.map (fun (power, coefficient) => AddMonoidAlgebra.single power coefficient)).sum

omit [DecidableEq S] in
@[simp] private theorem denote_nil : denote ([] : Terms S) = 0 := rfl

omit [DecidableEq S] in
@[simp] private theorem denote_cons (i : ℤ) (a : S) (tail : Terms S) :
    denote ((i, a) :: tail) = AddMonoidAlgebra.single i a + denote tail := rfl

private def addTerm (power : ℤ) (coefficient : S) : Terms S → Terms S
  | [] => if coefficient = 0 then [] else [(power, coefficient)]
  | (i, a) :: tail =>
    if i = power then
      if coefficient + a = 0 then tail else (i, coefficient + a) :: tail
    else (i, a) :: addTerm power coefficient tail

private def addTerms : Terms S → Terms S → Terms S
  | [], ys => ys
  | (power, coefficient) :: tail, ys => addTerm power coefficient (addTerms tail ys)

private def shiftTerms (power : ℤ) (coefficient : S) (terms : Terms S) : Terms S :=
  terms.map (fun (i, a) => (i + power, a * coefficient))

private theorem denote_addTerm (power : ℤ) (coefficient : S) (terms : Terms S) :
    denote (addTerm power coefficient terms) = AddMonoidAlgebra.single power coefficient + denote terms := by
  induction terms with
  | nil => by_cases h : coefficient = 0 <;> simp [addTerm, h]
  | cons term tail ih =>
    rcases term with ⟨i, a⟩
    by_cases h : i = power
    · subst i
      by_cases hz : coefficient + a = 0
      · simp only [addTerm, ite_eq_left True.intro, hz, denote_cons, ← add_assoc,
          ← AddMonoidAlgebra.single_add, AddMonoidAlgebra.single_zero, zero_add]
      · simp only [addTerm, ite_eq_left True.intro, ite_eq_right hz, denote_cons,
          AddMonoidAlgebra.single_add, add_assoc]
    · simp only [addTerm, ite_eq_right h, denote_cons, ih, add_left_comm]

@[simp] private theorem denote_addTerms (a b : Terms S) :
    denote (addTerms a b) = denote a + denote b := by
  induction a with
  | nil => simp [addTerms]
  | cons term tail ih =>
    rcases term with ⟨i, x⟩
    simp only [addTerms, denote_addTerm, ih]
    rw [denote_cons, add_assoc]

omit [DecidableEq S] in
@[simp] private theorem denote_shiftTerms (power : ℤ) (coefficient : S) (a : Terms S) :
    denote (shiftTerms power coefficient a) = denote a * AddMonoidAlgebra.single power coefficient := by
  induction a with
  | nil => simp [shiftTerms]
  | cons term tail ih =>
    rcases term with ⟨i, x⟩
    change AddMonoidAlgebra.single (i + power) (x * coefficient) +
        denote (shiftTerms power coefficient tail) =
      (AddMonoidAlgebra.single i x + denote tail) * AddMonoidAlgebra.single power coefficient
    rw [add_mul, AddMonoidAlgebra.single_mul_single, ih]

private noncomputable def denoteRow (r : Row S) : Fin 3 → LaurentPolynomial S :=
  ![denote r.1, denote r.2.1, denote r.2.2]

private def step : Letter → Row S → Row S
  | p1, (a, b, c) => (shiftTerms 1 (-1) a, addTerms a b, c)
  | p2, (a, b, c) => (addTerms a (shiftTerms 1 1 b), shiftTerms 1 (-1) b, addTerms b c)
  | p3, (a, b, c) => (a, addTerms b (shiftTerms 1 1 c), shiftTerms 1 (-1) c)
  | n1, (a, b, c) => (shiftTerms (-1) (-1) a, addTerms (shiftTerms (-1) 1 a) b, c)
  | n2, (a, b, c) => (addTerms a b, shiftTerms (-1) (-1) b, addTerms (shiftTerms (-1) 1 b) c)
  | n3, (a, b, c) => (a, addTerms b c, shiftTerms (-1) (-1) c)

private def evalWord : List Letter → Row S → Row S
  | [], r => r
  | letter :: tail, r => evalWord tail (step letter r)

end Terms

private noncomputable def invMatrix : Gen → M
  | s1 => !![-T (-1), T (-1), 0; 0, 1, 0; 0, 0, 1]
  | s2 => !![1, 0, 0; 1, -T (-1), T (-1); 0, 0, 1]
  | s3 => !![1, 0, 0; 0, 1, 0; 0, 1, -T (-1)]

private theorem genUnit_inv_val (g : Gen) : ((genUnit g)⁻¹).val = invMatrix g := by
  have ht : t * (T (-1) : R) = 1 := by
    unfold t
    rw [← T_add]
    rfl
  have h : (genUnit g).val * invMatrix g = 1 := by
    cases g <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [genMatrix, invMatrix, Matrix.mul_apply, Fin.sum_univ_three, ht]
  calc
    ((genUnit g)⁻¹).val = ((genUnit g)⁻¹).val * ((genUnit g).val * invMatrix g) := by rw [h, mul_one]
    _ = invMatrix g := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem rho_sigma_inv (g : Gen) : (rho (sigma g)⁻¹).val = invMatrix g := by
  have h : rho (sigma g) = genUnit g := Units.ext (rho_sigma g)
  rw [map_inv, h, genUnit_inv_val]

private theorem denoteRow_step (p : ℕ) (letter : Letter) (r : Row (ZMod p)) :
    denoteRow (step letter r) = denoteRow r ᵥ* (rhoMod p letter.toBraid).val := by
  rcases r with ⟨a, b, c⟩
  funext j
  fin_cases j <;> cases letter <;>
    simp only [Letter.toBraid, rhoMod_val, rho_sigma, rho_sigma_inv] <;>
    simp [denoteRow, step, genMatrix, invMatrix, t, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private theorem denoteRow_evalWord (p : ℕ) (word : List Letter) (r : Row (ZMod p)) :
    denoteRow (evalWord word r) = denoteRow r ᵥ* (rhoMod p (braidWord word)).val := by
  induction word generalizing r with
  | nil => simp [evalWord, braidWord]
  | cons letter tail ih =>
    rw [evalWord, ih, denoteRow_step]
    simp [braidWord, vecMul_vecMul]

private def basis (i : Fin 3) : Row (ZMod p) :=
  (if i = 0 then [(0, 1)] else [], if i = 1 then [(0, 1)] else [],
    if i = 2 then [(0, 1)] else [])

private theorem denoteRow_basis (i : Fin 3) :
    denoteRow (basis (p := p) i) = Pi.single i (1 : LaurentPolynomial (ZMod p)) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [denoteRow, basis]

private theorem modularIdentity (p : ℕ) (word : List Letter)
    (h : ∀ i : Fin 3, evalWord word (basis (p := p) i) = basis i) :
    rhoMod p (braidWord word) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  have e := congrFun (denoteRow_evalWord p word (basis i)) j
  rw [h i, denoteRow_basis, Matrix.single_vecMul] at e
  simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using e.symm

/-- The fourth power of Cooper–Long's modulo-two commutator. -/
def modTwo : Braid := braidWord modTwoWord

/-- The Cooper–Long modulo-three relation, expanded in Artin generators. -/
def modThree : Braid := braidWord modThreeWord

/-- Gibson–Williamson–Yacobi's modulo-five witness. -/
def modFive : Braid := braidWord modFiveWord

section Certificates

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The Cooper–Long commutator has identity Burau matrix modulo two. -/
theorem modTwo_rhoMod : rhoMod 2 modTwo = 1 := by
  apply modularIdentity
  intro i
  fin_cases i <;> decide

/-- The expanded Cooper–Long relation has identity Burau matrix modulo three. -/
theorem modThree_rhoMod : rhoMod 3 modThree = 1 := by
  apply modularIdentity
  intro i
  fin_cases i <;> decide

/-- The Gibson–Williamson–Yacobi witness has identity Burau matrix modulo five. -/
theorem modFive_rhoMod : rhoMod 5 modFive = 1 := by
  apply modularIdentity
  intro i
  fin_cases i <;> decide

end Certificates
end ModularWitnesses
end Burau4
