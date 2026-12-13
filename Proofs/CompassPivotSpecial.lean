import Proofs.CompassPivotCentral

/-! At X=1 both steps induce cyclic permutations on the augmentation plane. A nonzero shear cannot do so. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


def root (i : Fin 3) : ZM :=
  ![!![1,0,0;-1,0,0;0,0,0],!![0,0,0;1,0,0;-1,0,0],!![-1,0,0;0,0,0;1,0,0]] i

def cycles (A : PM) := ∃ k : Fin 3, ∀ i, atOnePoly A * root i = root (i+k)

theorem cycles.mul {A B : PM} (ha : cycles A) (hb : cycles B) : cycles (A*B) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨b+a,fun i => by rw [map_mul,mul_assoc,hb,ha,add_assoc]⟩

theorem cycles_step (d : Bool) : cycles (step X d) := by
  have he : atOnePoly (step X d) = step 1 d := by
    change (step X d).map (evalRingHom 1) = _
    apply Matrix.ext
    intro i j
    cases d <;> fin_cases i <;> fin_cases j <;> simp [step]
  refine ⟨if d then 1 else 2,?_⟩
  rw [he]
  clear he
  revert d
  decide

theorem cycles_word (w : List Bool) : cycles (pencil w) := by
  induction w with
  | nil => exact ⟨0,fun i => by simp [pencil]⟩
  | cons d w ih => rw [pencil_cons]; exact (cycles_step d).mul ih

theorem scale_one (k : ℕ) : atOnePoly (Match.lift k 1) = 1 := by
  change ((X^k : ℤ[X]) • (1 : PM)).map (evalRingHom 1) = _
  apply Matrix.ext
  intro i j
  simp [Matrix.one_apply]
  split <;> simp

theorem cycles_pull (w : List Bool) : cycles (Match.pull w) := by
  obtain ⟨k,hk⟩ := cycles_word w
  refine ⟨-k,fun i => ?_⟩
  have he := hk (i + -k)
  rw [add_assoc,neg_add_cancel,add_zero] at he
  rw [← he,← mul_assoc,← map_mul,Match.pull_spec,scale_one,one_mul]

theorem shear_cyclic {x y : ℤ[X]} (h : cycles (shear x y)) :
    eval 1 x = 1 ∧ eval 1 y = 0 := by
  obtain ⟨k,hk⟩ := h
  have he : atOnePoly (shear x y) =
      !![eval 1 x,0,0; 0,eval 1 x-eval 1 y,-eval 1 y; 0,eval 1 y,eval 1 x+eval 1 y] := by
    change (shear x y).map (evalRingHom 1) = _
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [shear]
  have h0 := hk 0
  have h1 := hk 1
  rw [he] at h0 h1
  fin_cases k <;> norm_num [root] at h0 h1
  omega

end
end Burau4.Compass.Pivot
