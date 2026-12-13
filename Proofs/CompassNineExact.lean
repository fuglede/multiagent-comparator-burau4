import Proofs.CompassNineSymbol

/-! The integer tests together with the nine phases characterize
a scalar matrix and its first derivative at the cube root. -/
namespace Burau4.Compass.Nine
open Polynomial
noncomputable section

def scalarJet (w : List Bool) (a : ℕ) :=
  valueM w = (scalar a).map ev ∧ derivM w = (scalar a).map jet

def exactTest (w : List Bool) (a : ℕ) :=
  ∀ i, finish i w = i ∧ mulPhase i w = ev (X^a) ∧ fee i w = 4*(a : ℤ)

theorem scalar_matrices (a : ℕ) :
    (scalar a).map ev = ev (X^a) • (1 : KM) ∧
    (scalar a).map jet = ((a : K)*ev (X^a)) • (1 : KM) := by
  constructor <;> apply Matrix.ext <;> intro i j <;> by_cases hh : i = j <;>
    simp [scalar,hh,jet_pow,show jet 0 = 0 by simp [jet]]

variable {w : List Bool} {a : ℕ}

theorem scalar_test (h : scalarJet w a) : exactTest w a := by
  obtain ⟨hb,hd⟩ := h
  rw [(scalar_matrices _).1] at hb
  rw [(scalar_matrices _).2] at hd
  intro i
  have he := congrArg (scale (inverse i w)) (value_rep i w).symm
  rw [hb,mult_smul,mult_one,scale_scale,scale_scale,mul_comm (inverse _ _),phase_unit,
    show ∀ v, scale 1 v = v by intro v; simp [scale]] at he
  obtain ⟨hs,hp⟩ := distinguish he
  have hu : mulPhase i w = ev (X^a) := by
    calc
      _ = mulPhase i w * (inverse i w * ev (X^a)) := by rw [hp,mul_one]
      _ = _ := by rw [← mul_assoc,phase_unit,one_mul]
  have ht := (observed_spec i w).1
  rw [observed,hs,hd,mult_smul,mult_one,inner_scale,norm_rep,
    ← mul_assoc,mul_left_comm (inverse i w),hp,mul_one,tr_scalar] at ht
  exact ⟨hs,hu,ht.symm⟩

theorem scalar_of_test (h : exactTest w a) : scalarJet w a := by
  unfold scalarJet
  rw [(scalar_matrices _).1,(scalar_matrices _).2]
  constructor
  · apply separate
    intro i
    rw [value_rep,(h i).1,(h i).2.1,mult_smul,mult_one]
  · apply separate
    intro i
    obtain ⟨hs,hp,hf⟩ := h i
    obtain ⟨ht,hi⟩ := observed_spec i w
    rw [hs,sub_self] at hi
    have hu : observed i w = (a : K)*2 := by
      have hh := tr_scalar a
      have hm : ((a : K)*2).im = 0 := by
        clear hf ht hh hp h
        induction a with
        | zero => simp
        | succ a ih =>
          rw [Nat.cast_succ,add_mul,one_mul,QuadraticAlgebra.im_add,ih]
          rfl
      unfold tr at ht hh
      ext <;> omega
    rw [mult_smul,mult_one,inner_scale,norm_rep,← hp,mul_comm (a : K),mul_assoc]
    rw [← hu,observed,hs,← mul_assoc,phase_unit,one_mul]

theorem exact_iff (w : List Bool) (a : ℕ) : scalarJet w a ↔ exactTest w a :=
  ⟨scalar_test,scalar_of_test⟩

end
end Burau4.Compass.Nine
