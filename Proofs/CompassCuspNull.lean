import Proofs.CompassCuspForm

/-! An isotropic column orthogonal to a seed is on the same line. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

def null (v : V) := dual v ⬝ᵥ v = 0

def primitive (v : V) := ∃ u : V, u ⬝ᵥ v = 1

theorem col_primitive (d : Bool) : primitive (col d) := by
  cases d
  · exact ⟨![0,1,0],by decide +kernel⟩
  · exact ⟨![1,0,0],by decide +kernel⟩

theorem primitive_step {v : V} (h : primitive v) (d : Bool) : primitive (step s d *ᵥ v) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u ᵥ* invStep d,by rw [dotProduct_mulVec,vecMul_vecMul,(inverse d).2,vecMul_one,hu]⟩

theorem null_step {v : V} (h : null v) (d : Bool) : null (step s d *ᵥ v) := by
  rwa [null,dotProduct_mulVec,dual_step]

def side : V := ![0,-s,1]

theorem decompose (v : V) (d : Bool) (hh : dual (col d) ⬝ᵥ v = 0) :
    ∃ a b : E, v = a • col d + b • side := by
  let a := if d then v 0 else (1-s) * v 0
  let w := v - a • col d
  have hw : w 0 = 0 := by
    cases d <;> simp [w,a,col]
    rw [mul_right_comm,show (1-s)*s = 1 by decide,one_mul]; exact sub_self _
    exact sub_self _
  have hu : dual (col d) ⬝ᵥ w = 0 := by
    rw [show w = v - a • col d from rfl,dotProduct_sub,dotProduct_smul,hh,col_zero,smul_zero,
      sub_zero]
  have he : w 1 = -(w 2 * s) := by
    rw [dual_col] at hu
    cases d <;> simp [row,dotProduct,Fin.sum_univ_three,hw] at hu <;> linear_combination hu
  have ht : w = w 2 • side := by
    funext j
    fin_cases j <;> simp [side,hw,he]
  refine ⟨a,w 2,?_⟩
  rw [← ht]
  unfold w; abel

theorem collinear {v : V} (h : null v) (d : Bool) (hh : dual (col d) ⬝ᵥ v = 0) :
    ∃ a : E, v = a • col d := by
  obtain ⟨a,b,rfl⟩ := decompose v d hh
  have hw : dual (a • col d + b • side) = conj a • dual (col d) + conj b • dual side := by
    have hu : conj ∘ (a • col d + b • side) =
        conj a • (conj ∘ col d) + conj b • (conj ∘ side) := by funext i; simp
    rw [dual,hu,add_vecMul,smul_vecMul,smul_vecMul]; rfl
  have h₁ : dual (col d) ⬝ᵥ side = 0 := by cases d <;> decide +kernel
  have h₂ : dual side ⬝ᵥ col d = 0 := by cases d <;> decide +kernel
  have h₃ : dual side ⬝ᵥ side = s := by decide +kernel
  simp only [null,hw,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,col_zero,
    h₁,h₂,h₃,mul_zero,zero_add,smul_eq_mul] at h
  have hb : b = 0 := by
    rw [← mul_assoc,times_conj] at h
    exact sq_zero (Int.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by decide)))
  exact ⟨a,by rw [hb,zero_smul,add_zero]⟩

end
end Burau4.Compass.Cusp
