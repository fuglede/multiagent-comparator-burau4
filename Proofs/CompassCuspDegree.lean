import Proofs.CompassCuspLeading

/-! After reduction every entry has exactly the degree of the reduced word. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

abbrev F := Matrix (Fin 3) (Fin 3) E[X]
def insert : M →+* F := (Polynomial.C : E →+* E[X]).mapMatrix

def family (B : M) : List Axis → F
  | [] => insert B
  | x::l => family B l + (X : E[X]) • (insert (term x) * family B l)

theorem family_eval (B : M) (l : List Axis) (k : ℕ) :
    (evalRingHom (k : E)).mapMatrix (family B l) = prod k l * B := by
  have he (A : M) : (evalRingHom (k : E)).mapMatrix (insert A) = A := by
    apply Matrix.ext; intro i j
    simp [insert]
  induction l with
  | nil => simp [family,prod,he]
  | cons x l ih =>
    rw [family,map_add,Ray.scalar_map,map_mul,ih,he,
      show evalRingHom (k : E) X = k by simp,show prod k (x::l) = shear k x * prod k l from rfl,
      shear,mul_assoc,add_mul,one_mul,smul_mul_assoc]

theorem family_coeff (B : M) (x : Axis) (l : List Axis) (i j : Fin 3) (n : ℕ) :
    (family B (x::l) i j).coeff (n+1) =
      (family B l i j).coeff (n+1) +
        ∑ t, term x i t * (family B l t j).coeff n := by
  simp [family,insert,Matrix.mul_apply,smul_eq_mul,Polynomial.coeff_X_mul,
    Fin.sum_univ_three]

theorem family_degree (B : M) (l : List Axis) (i j : Fin 3) :
    (family B l i j).natDegree ≤ l.length ∧
    (family B l i j).coeff l.length = (top l * B) i j := by
  induction l generalizing i with
  | nil => simp [family,insert,top]
  | cons x l ih =>
    rw [List.length_cons]
    constructor
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      rintro (_|n) hn
      · omega
      rw [family_coeff,coeff_eq_zero_of_natDegree_lt ((ih i).1.trans_lt (by omega))]
      simp [fun t => coeff_eq_zero_of_natDegree_lt ((ih t).1.trans_lt (show l.length < n by omega))]
    · rw [family_coeff,coeff_eq_zero_of_natDegree_lt ((ih i).1.trans_lt (by omega)),zero_add,
        show top (x::l) = term x * top l from rfl, mul_assoc, Matrix.mul_apply]
      simp only [fun t => (ih t).2]

theorem exact_degree {l : List Axis} (hr : reduced l) (hn : l ≠ []) (w : List Bool) (i j : Fin 3) :
    let f := family (spec (pencil w)) l i j
    f ≠ 0 ∧ f.natDegree = l.length := by
  obtain ⟨hl,he⟩ := family_degree (spec (pencil w)) l i j
  have ht := he.symm ▸ top_ne hr hn w i j
  exact ⟨fun h => ht (by rw [h,coeff_zero]),natDegree_eq_of_le_of_coeff_ne_zero hl ht⟩

end
end Burau4.Compass.Cusp
