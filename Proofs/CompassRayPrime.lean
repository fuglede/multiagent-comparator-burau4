import Proofs.CompassRayProduct

/-! Reduce the lowest coefficient modulo three. On two distinct
axes the inner product is a unit. The line and complementary plane
have the same leading matrix up to sign. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

abbrev M3 := Matrix (Fin 3) (Fin 3) (ZMod 3)
def prime : ℤ[X] →+* ZMod 3 := eval₂RingHom (Int.castRingHom _) 0
def reduce : PM →+* M3 := prime.mapMatrix

theorem prime_X : prime X = 0 := eval₂_X _ _

theorem reduce_line (a : Axis) : reduce (line a) = outer a a := by
  have he (k : Fin 3) : prime (v a k) = v a k := by
    fin_cases a <;> fin_cases k <;> simp [v]
  apply Matrix.ext; intro i j
  change prime (v a i * v a j) = _
  rw [map_mul,he,he]; rfl

theorem reduce_rest (a : Axis) : reduce (rest a) = -outer a a := by
  rw [rest,map_sub,reduce_line,reduce,scalar_map,map_ofNat,show (3 : ZMod 3) = 0 from rfl,
    zero_smul,zero_sub]

def trim (x : Atom) : Atom := ⟨x.a,x.n-x.m,x.m-x.n⟩

theorem factor_trim (x : Atom) :
    factor x = (X^min x.n x.m : ℤ[X]) • factor (trim x) := by
  simp only [factor,trim,smul_add,← mul_smul,← pow_add,
    show min x.n x.m + (x.n - x.m) = x.n by omega,
    show min x.n x.m + (x.m - x.n) = x.m by omega]

theorem reduce_trim (x : Atom) (h : x.n ≠ x.m) :
    ∃ c : ZMod 3, c ≠ 0 ∧ reduce (factor (trim x)) = c • outer x.a x.a := by
  have hs (a : Axis) : prime.mapMatrix (line a) = outer a a := reduce_line a
  have ht (a : Axis) : prime.mapMatrix (rest a) = -outer a a := reduce_rest a
  rcases lt_or_gt_of_ne h with he|he
  · refine ⟨1,one_ne_zero,?_⟩
    simp only [trim,factor,reduce,map_add,scalar_map,map_pow,prime_X,hs,ht,Nat.sub_eq_zero_of_le he.le,
      zero_pow (Nat.sub_pos_of_lt he).ne']
    simp
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    simp only [trim,factor,reduce,map_add,scalar_map,map_pow,prime_X,hs,ht,Nat.sub_eq_zero_of_le he.le,
      zero_pow (Nat.sub_pos_of_lt he).ne']
    simp

theorem dot_ne (a b : Axis) (h : a ≠ b) : (v a ⬝ᵥ v b : ZMod 3) ≠ 0 := by
  revert a b
  decide

theorem v_ne (a : Axis) (i : Fin 3) : (v a i : ZMod 3) ≠ 0 := by
  revert a i
  decide

end
end Burau4.Compass.Ray
