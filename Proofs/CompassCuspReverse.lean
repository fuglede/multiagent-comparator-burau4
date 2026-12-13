import Proofs.CompassCuspOrdered

/-! A symmetric form for word reversal. A return and its reverse have the same link. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open OpenSlot (Carries MinimalLine)

def form : PM :=
  !![2*X^2,X+X^2,X^2+X^3; X+X^2,1+X,X+X^3; X^2+X^3,X+X^3,X^3+X^4]

theorem form_det : form.det ≠ 0 := by
  intro he
  have hh := congrArg (eval (2 : ℤ)) he
  norm_num [form,det_fin_three] at hh

theorem form_step (d : Bool) : form * step X d = (step X d)ᵀ * form := by
  apply Matrix.ext; intro i j
  cases d <;> fin_cases i <;> fin_cases j <;>
    simp [step,form,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem form_proj : form * projector = projectorᵀ * form := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [projector,form,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem form_word (w : List Bool) : form * pencil w = (pencil w.reverse)ᵀ * form := by
  induction w with
  | nil => simp [pencil]
  | cons d w ih =>
    rw [pencil_cons,← mul_assoc,form_step,mul_assoc,ih,List.reverse_cons,pencil_append,
      pencil_cons,show pencil [] = 1 from rfl,mul_one,transpose_mul,mul_assoc]

theorem link_reverse (w : List Bool) : link w.reverse = link w := by
  have he : (pencil w.reverse * projector)ᵀ * form = form * (projector * pencil w) := by
    rw [transpose_mul,mul_assoc,← form_word,← mul_assoc,← form_proj,mul_assoc]
  have ht := trace_move he form_det
  rw [trace_transpose,trace_mul_comm,proj_trace,proj_trace] at ht
  exact ht

theorem reverse_return {w : List Bool} (h : Carries w true) : Carries w.reverse true := by
  obtain ⟨a,ha⟩ := (OpenSlot.carries_iff_phase _).mp h
  exact (OpenSlot.carries_iff_phase _).mpr ⟨a,by simpa [phase,link_reverse] using ha⟩

theorem reverse_minimal {w : List Bool} (h : MinimalLine w) : MinimalLine w.reverse := by
  refine ⟨by simpa using h.hasQ,reverse_return h.returns,?_⟩
  intro t ht hr hq hp
  simpa using h.shortest _ (by simpa using ht) (reverse_return hr) (by simpa using hq)
    (by simpa using hp)

end
end Burau4.Compass.Cusp
