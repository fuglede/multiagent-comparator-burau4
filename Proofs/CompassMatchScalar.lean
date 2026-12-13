import Proofs.CompassMatchTriple

/-! Autocorrelations of the line pairings. Their three small specializations will control the lowest possible degrees. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

open LaurentPolynomial

def rating (x : ℤ[X]) : R := LaurentNorm.scalar (incl x)
def delta : R := rating disc

theorem scalar_mul (x y : R) :
    LaurentNorm.scalar (x*y) = LaurentNorm.scalar x * LaurentNorm.scalar y := by
  simp only [LaurentNorm.scalar,map_mul]
  ring

theorem scalar_u : LaurentNorm.scalar u = 1 := by
  rw [LaurentNorm.scalar,show invert u = z by simp [u,z,t],uz]

theorem rating_mul (x y : ℤ[X]) : rating (x*y) = rating x * rating y := by
  rw [rating,map_mul,scalar_mul]; rfl

theorem rating_pow (k : ℕ) : rating (X^k) = 1 := by
  rw [rating,map_pow,incl_X,LaurentNorm.scalar,map_pow,← mul_pow,
    show u * invert u = 1 from scalar_u,one_pow]

theorem rating_symm (x : ℤ[X]) : invert (rating x) = rating x := by
  have he (y : R) : invert (invert y) = y := by
    apply LaurentPolynomial.ext; intro i; simp
  rw [rating,LaurentNorm.scalar,map_mul,he,mul_comm]

theorem delta_eq : delta = (u+z-1)^2 := by
  have hd : incl disc = u * (u+z-1) := by
    rw [disc,map_add,map_sub,map_one,map_pow,incl_X]
    linear_combination -uz
  rw [delta,rating,hd,scalar_mul,scalar_u,one_mul,LaurentNorm.scalar,map_sub,map_add,
    show invert u = z by simp [u,z,t],show invert z = u by simp [u,z,t],
    map_one,add_comm z u,pow_two]

abbrev G := QuadraticAlgebra ℤ (-1) 0
def ii : G := ⟨0,1⟩
def iUnit : Gˣ := ⟨ii,-ii,by decide,by decide⟩
def plus : R →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id _) (-1 : ℤˣ)
def minus : R →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id _) (1 : ℤˣ)
def fourth : R →+* G := LaurentPolynomial.eval₂ (Int.castRingHom _) iUnit

theorem value_u : plus u = 1 ∧ minus u = -1 ∧ fourth u = ii := by
  simp [plus,minus,fourth,u,LaurentPolynomial.eval₂_T]
  decide +kernel

theorem value_z : plus z = 1 ∧ minus z = -1 ∧ fourth z = -ii := by
  simp [plus,minus,fourth,z,t,LaurentPolynomial.eval₂_T]
  decide +kernel

structure Good (x : R) : Prop where
  symm : invert x = x
  p : plus x = 1
  m : minus x = 1 ∨ minus x = 9
  i : fourth x = 1

theorem delta_good : Good delta := by
  refine ⟨rating_symm _,?_,Or.inr ?_,?_⟩ <;>
    rw [delta_eq,map_pow,map_sub,map_add,map_one]
  · rw [value_u.1,value_z.1]; decide
  · rw [value_u.2.1,value_z.2.1]; decide
  · rw [value_u.2.2,value_z.2.2]; decide

end
end Burau4.Compass.Match
