import Proofs.CompassNineCriteria

/-! Arithmetic at the primitive sixth root s. The norm is positive definite. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

abbrev E := QuadraticAlgebra ℤ (-1) 1
def s : E := ⟨0,1⟩

def conj : E →+* E where
  toFun x := ⟨x.re + x.im, -x.im⟩
  map_zero' := by decide
  map_one' := by decide
  map_add' x y := by ext <;> simp <;> ring
  map_mul' x y := by ext <;> simp <;> ring

def sq (x : E) : ℤ := x.re^2 + x.re*x.im + x.im^2

theorem sq_mul (x y : E) : sq (x*y) = sq x * sq y := by
  simp [sq]
  ring

theorem sq_nonneg' (x : E) : 0 ≤ sq x := by
  unfold sq
  nlinarith [sq_nonneg x.re,sq_nonneg x.im,sq_nonneg (x.re+x.im)]

theorem sq_zero {x : E} (h : sq x = 0) : x = 0 := by
  unfold sq at h
  have hh : x.re^2 + x.im^2 ≤ 0 := by nlinarith [sq_nonneg (x.re+x.im)]
  ext <;> simp <;> nlinarith [sq_nonneg x.re,sq_nonneg x.im]

scoped instance domain : IsDomain E := by
  let _ : NoZeroDivisors E := ⟨fun {x y} h => by
    have hu := sq_mul x y
    rw [h,show sq 0 = 0 by decide] at hu
    exact (mul_eq_zero.mp hu.symm).imp sq_zero sq_zero⟩
  exact NoZeroDivisors.to_isDomain _

theorem times_conj (x : E) : x * conj x = (sq x : E) := by
  ext <;> simp [conj] <;> (try unfold sq) <;> ring

theorem unit_scalar {x y : E} (h : x*y = 1) : x * conj x = 1 := by
  have hh : sq x * sq y = 1 := by rw [← sq_mul,h]; decide
  have hu := Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,hh.symm⟩)
  have he : sq x = 1 := by have := sq_nonneg' x; omega
  rw [times_conj,he,Int.cast_one]

abbrev M := Matrix (Fin 3) (Fin 3) E
abbrev V := Fin 3 → E

def ev : ℤ[X] →+* E := eval₂RingHom (Int.castRingHom _) s
def spec : PM →+* M := ev.mapMatrix

theorem spec_step (d : Bool) : spec (step X d) = step s d := by
  have hx : ev X = s := eval₂_X _ _
  apply Matrix.ext; intro i j
  cases d <;> fin_cases i <;> fin_cases j <;> simp [spec,step,hx]

end
end Burau4.Compass.Cusp
