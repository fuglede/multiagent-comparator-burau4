import Proofs.CompassRay

/-! At X = -1 the constant steps permute four lines. The rank
one matrix on each is three times the orthogonal projection. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

abbrev Axis := Fin 4

def v {K : Type} [CommRing K] (a : Axis) : Fin 3 → K :=
  ![![1,1,1],![1,1,-1],![1,-1,1],![1,-1,-1]] a

def outer {K : Type} [CommRing K] (a b : Axis) : Matrix (Fin 3) (Fin 3) K :=
  fun i j => v a i * v b j

def line (a : Axis) : PM := outer a a
def rest (a : Axis) : PM := (3 : ℤ[X]) • (1 : PM) - line a

theorem outer_mul {K : Type} [CommRing K] (a b c d : Axis) :
    (outer a b : Matrix (Fin 3) (Fin 3) K) * outer c d =
      (v b ⬝ᵥ v c : K) • outer a d := by
  apply Matrix.ext; intro i j
  simp [outer,Matrix.mul_apply,dotProduct,Fin.sum_univ_three]
  ring

theorem line_sq (a : Axis) : line a * line a = (3 : ℤ[X]) • line a := by
  have he : (v a ⬝ᵥ v a : ℤ[X]) = 3 := by
    fin_cases a <;> norm_num [v,dotProduct,Fin.sum_univ_three]
  exact (outer_mul _ _ _ _).trans (by rw [he]; rfl)

theorem signed_proj : signed projector = line 1 := by
  rw [signed,RingHom.comp_apply,mark_proj]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,line,outer,v]

theorem signed_q : signed qLine = line 2 := by
  rw [signed,qLine,map_neg,RingHom.comp_apply,mark_jump]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,line,outer,v]

theorem signed_disc : signed (disc • (1 : PM)) = (3 : ℤ[X]) • (1 : PM) := by
  rw [signed,mark,RingHom.comp_apply,scalar_map,scalar_map,map_one,map_one]
  norm_num [disc]

def act (d : Bool) (a : Axis) : Axis :=
  if d then ![2,1,3,0] a else ![1,3,2,0] a

theorem turn_line (d : Bool) (a : Axis) :
    step (-1) d * line a = line (act d a) * step (-1) d := by
  have h (x : ℤ) (d : Bool) (a : Axis) (hx : x = -1) :
      step x d * outer a a = outer (act d a) (act d a) * step x d := by
    subst x
    revert d a
    decide
  have he := congrArg (Polynomial.C : ℤ →+* ℤ[X]).mapMatrix (h _ d a rfl)
  have hc : (Polynomial.C : ℤ →+* ℤ[X]).mapMatrix (step (-1) d) = step (-1) d := by
    rw [← mark_step]; exact signed_step d
  have ht (i : Axis) : (Polynomial.C : ℤ →+* ℤ[X]).mapMatrix (outer i i) = line i := by
    have hv (k : Fin 3) : (Polynomial.C : ℤ →+* ℤ[X]) (v i k) = v i k := by
      fin_cases i <;> fin_cases k <;> simp [v]
    apply Matrix.ext; intro j k
    change Polynomial.C (v i j * v i k : ℤ) = _
    rw [map_mul,hv,hv]; rfl
  rwa [map_mul,map_mul,hc,ht,ht] at he

end
end Burau4.Compass.Ray
