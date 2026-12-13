import Proofs.CompassCuspOrbit

/-! No coordinate can disappear. Reduction of s to minus one modulo three turns every step into a signed permutation. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section


def res : E →+* ZMod 3 where
  toFun x := x.re - x.im
  map_zero' := by decide
  map_one' := by decide
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp
    have he : (3 : ZMod 3) = 0 := by decide
    linear_combination -(x.im : ZMod 3) * y.im * he

def live (a : E) := res a ≠ 0

def full (v : V) := ∀ i, live (v i)

theorem live.ne {a : E} (h : live a) : a ≠ 0 := by
  rintro rfl
  exact h (map_zero _)

theorem seed_live (d : Bool) : full (col d) ∧ full (dual (col d)) := by
  rw [dual_col]
  constructor <;> intro i <;> cases d <;> fin_cases i <;> unfold live <;> decide +kernel

theorem step_live (v : V) (d : Bool) (h : full v) : full (step s d *ᵥ v) := by
  have he : (step s d).map res = step (-1) d := by cases d <;> decide +kernel
  intro i
  rw [live,res.map_mulVec,he]
  cases d <;> fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_three,step] <;> exact h _

theorem row_live (v : V) (d : Bool) (h : full v) : full (v ᵥ* step s d) := by
  have he : (step s d).map res = step (-1) d := by cases d <;> decide +kernel
  intro i
  rw [live,res.map_vecMul,he]
  cases d <;> fin_cases i <;> simp [vecMul,dotProduct,Fin.sum_univ_three,step] <;> exact h _

theorem undo_live (v : V) (d : Bool) (h : full v) : full (v ᵥ* invStep d) := by
  have he : (invStep d).map res = (step (-1) d)ᵀ := by cases d <;> decide +kernel
  intro i
  rw [live,res.map_vecMul,he,vecMul_transpose]
  cases d <;> fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_three,step] <;> exact h _

theorem Orbit.full {v : V} (h : Orbit v) : full v ∧ full (dual v) := by
  induction h with
  | start d => exact seed_live d
  | turn d _ ih =>
    rw [dual_pull]
    exact ⟨step_live _ _ ih.1,undo_live _ _ ih.2⟩

end
end Burau4.Compass.Cusp
