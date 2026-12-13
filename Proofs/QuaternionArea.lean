import Proofs.QuaternionPairs
import Proofs.QuaternionGraded

/-! The bracket reads four combinations of the six signed areas of
two Gaussian translations. A decomposable area in its kernel is zero
by the Plücker identity over the integers. -/
namespace Burau4.QuaternionCover
open NormalizedReflectionFrame
open scoped commutatorElement

def coords (v : V) : Fin 4 → ℤ :=
  ![v.toAdd.1.re,v.toAdd.1.im,v.toAdd.2.re,v.toAdd.2.im]

def area (v w : V) (i j : Fin 4) :=
  coords v i * coords w j - coords v j * coords w i

def wedges (v w : V) : Fin 4 → ℤ :=
  ![-2*area v w 0 1,-2*area v w 2 3,
    -(area v w 0 2 + area v w 1 3),area v w 1 2 - area v w 0 3]

def readout : Mat →+ (Fin 4 → ℤ) where
  toFun X := ![(X 0 0).im,(X 1 1).im,(X 0 1).re,(X 0 1).im]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' X Y := by funext i; fin_cases i <;> rfl

theorem read_bracket (v w : V) :
    readout (bracket (direction v) (direction w)) = wedges v w := by
  funext i
  fin_cases i <;> simp [readout,bracket,direction,bar,wedges,area,coords] <;> ring

private theorem plucker (v w : V) :
    area v w 0 1 * area v w 2 3 - area v w 0 2 * area v w 1 3 +
    area v w 0 3 * area v w 1 2 = 0 := by
  unfold area
  ring

theorem areas_zero {v w : V} (h : wedges v w = 0) : ∀ i j, area v w i j = 0 := by
  have ha := congrFun h 0
  have hb := congrFun h 1
  have hc := congrFun h 2
  have hd := congrFun h 3
  simp [wedges] at ha hb hc hd
  have he := plucker v w
  have hf : area v w 1 3 = -area v w 0 2 := by omega
  have hg : area v w 1 2 = area v w 0 3 := by omega
  rw [ha,hf,hg] at he
  have hu : area v w 0 2 = 0 := by nlinarith [sq_nonneg (area v w 0 3)]
  have hv : area v w 0 3 = 0 := by nlinarith [sq_nonneg (area v w 0 2)]
  have rev (i j : Fin 4) : area v w i j = -area v w j i := by
    unfold area; ring
  have diag (i : Fin 4) : area v w i i = 0 := by simp [area]
  intro i j
  fin_cases i <;> fin_cases j <;> first
    | solve | simp [diag,ha,hb,hf,hg,hu,hv]
    | rw [rev]; simp [ha,hb,hf,hg,hu,hv]

/-- Any two independent translations certify noncommutation, including
after iterated commutator replacements of either argument. -/
theorem separated_of_area (x y : cover) (i j : Fin 4)
    (h : area (vector x) (vector y) i j ≠ 0) : Separated x y := by
  apply separated_of_vectors
  intro e
  apply h
  apply areas_zero
  rw [← read_bracket,e,map_zero]

def commWord (L : List (cover × cover)) : F :=
  (L.map fun p => ⁅(p.1 : F),(p.2 : F)⁆).prod

noncomputable def total (L : List (cover × cover)) : Fin 4 → ℤ :=
  (L.map fun p => wedges (vector p.1) (vector p.2)).sum

private theorem comm_term (L : List (cover × cover)) :
    ∃ A, Term (commWord L) 2 A ∧ readout A = total L := by
  induction L with
  | nil => exact ⟨0,Term.one _,map_zero readout⟩
  | cons p L ih =>
    obtain ⟨A,hA,h⟩ := ih
    have hc := (first_term p.1).comm (first_term p.2) one_pos one_pos
    exact ⟨_,hc.mul hA (by decide),by rw [map_add,read_bracket,h]; rfl⟩

theorem total_zero (L : List (cover × cover)) (hk : rho (foldFree (commWord L)) = 1) :
    total L = 0 := by
  obtain ⟨A,hA,h⟩ := comm_term L
  rw [← h,hA.zero hk,map_zero]

theorem total_eq (L R : List (cover × cover)) (he : commWord L = commWord R) :
    total L = total R := by
  obtain ⟨A,hA,h⟩ := comm_term L
  obtain ⟨B,hB,g⟩ := comm_term R
  rw [he] at hA
  rw [← h,← g,hA.unique hB]

theorem initial_readout (L : List (cover × cover)) (h : commWord L ∈ ⁅cover,cover⁆) :
    readout (initial 1 ⟨commWord L,h⟩).toAdd = total L := by
  obtain ⟨A,hA,he⟩ := comm_term L
  exact (congrArg readout ((initial_term 1 ⟨commWord L,h⟩).unique hA)).trans he
end Burau4.QuaternionCover
