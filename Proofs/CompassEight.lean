import Proofs.CompassFlowCycle

/-! At X = 2 modulo 8, the row and column of the projector have
small finite orbits under Q. This controls orders of arbitrary Q runs. -/
namespace Burau4.Compass
open Matrix Polynomial
noncomputable section

abbrev M8 := Matrix (Fin 3) (Fin 3) (ZMod 8)
abbrev V8 := Fin 3 → ZMod 8
def atTwo : ℤ[X] →+* ZMod 8 := eval₂RingHom (Int.castRingHom _) 2
def modEight : PM →+* M8 := atTwo.mapMatrix
def p8 : M8 := step 2 true
def q8 : M8 := step 2 false
def w8 : V8 := ![1,1,2]
def v8 : V8 := ![1,6,2]

theorem atTwo_X : atTwo X = 2 := eval₂_X _ _

theorem modEight_step (d : Bool) : modEight (step X d) = step 2 d := by
  change (step X d).map atTwo = _
  apply Matrix.ext
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;> simp [step,atTwo_X]

theorem modEight_proj : modEight projector = vecMulVec v8 w8 := by
  change projector.map atTwo = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [projector,atTwo_X,vecMulVec,v8,w8] <;> decide

theorem bridge_eight (r : List Bool) :
    atTwo (bridge false false r) = w8 ⬝ᵥ (modEight (pencil r) *ᵥ v8) := by
  change modEight (projector * pencil r * projector) 0 0 = _
  rw [map_mul,map_mul,modEight_proj,vecMulVec_mul,mul_vecMulVec,vecMulVec_mulVec]
  simp [vecMulVec,dotProduct_mulVec,show w8 0 = 1 from rfl,show v8 0 = 1 from rfl]

def rows : Fin 6 → V8 := ![![1,1,2],![7,7,7],![2,1,1],![3,6,4],![3,5,3],![2,5,1]]
def cols : Fin 4 → V8 := ![![1,6,2],![1,4,1],![6,2,1],![1,2,6]]

theorem rows_mem (n : ℕ) : ∃ i, w8 ᵥ* (q8 ^ n) = rows i := by
  induction n with
  | zero => exact ⟨0,by rw [pow_zero,vecMul_one]; rfl⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    rw [pow_succ,← vecMul_vecMul,hi]
    refine ⟨![1,2,3,4,5,3] i,?_⟩
    fin_cases i <;> decide

theorem cols_mem (n : ℕ) : ∃ i, (q8 ^ n) *ᵥ v8 = cols i := by
  induction n with
  | zero => exact ⟨0,by rw [pow_zero,one_mulVec]; rfl⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    rw [pow_succ',← mulVec_mulVec,hi]
    refine ⟨![1,2,3,1] i,?_⟩
    fin_cases i <;> decide

end
end Burau4.Compass
