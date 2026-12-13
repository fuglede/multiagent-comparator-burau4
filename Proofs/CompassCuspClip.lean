import Proofs.CompassCuspCut

/-! Distinct consecutive labels certify nonvanishing of every clipped entry. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd word width)

theorem clip_degree (l : List Cmd) (i j : Fin 3) : (clip l i j).natDegree ≤ width l := by
  induction l generalizing i j with
  | nil => simp [clip,Matrix.one_apply]; split <;> simp
  | cons c l ih =>
    cases c with
    | fixed d =>
      have he : width (.fixed d :: l) = 1 + width l := by simp [width,word,Ray.slots]; omega
      rw [clip,he]
      apply OpenSlot.prod_degree _ ih
      intro a b
      simpa [pencil] using pencil_degree [d] a b
    | grow d m =>
      have he : width (.grow d m :: l) = 2 + width l := by simp [width,word,Ray.slots]; omega
      rw [clip,he]
      apply OpenSlot.prod_degree _ ih
      intro a b
      have hh : Ray.WidthM 2 (Ray.insertX (runBase d)) := by
        cases d
        · exact Ray.plane_width Ray.qLine_width
        · exact Ray.projector_width
      have ht := hh a b 0
      rw [show Ray.insertX (runBase d) a b = Polynomial.C (runBase d a b) from rfl,coeff_C_zero] at ht
      exact ht

theorem spec_axis (d : Bool) : spec (OpenSlot.axis d) = nilp (col d) := by
  have hx : ev X = s := eval₂_X _ _
  apply Matrix.ext; intro i j
  cases d <;> fin_cases i <;> fin_cases j <;>
    simp [spec,OpenSlot.axis,projector,qLine,jump,nilp,hx,col] <;> decide +kernel

theorem spec_base (d : Bool) :
    spec (runBase d) = (if d then 1 else -1 : E) • spec (OpenSlot.axis d) := by
  have hd : ev disc = 0 := by
    rw [disc,map_add,map_sub,map_one,map_pow,show ev X = s from eval₂_X _ _]
    decide
  cases d
  · rw [show runBase false = disc • (1 : PM) - OpenSlot.axis false from rfl,
      map_sub,show spec (disc • (1 : PM)) = 0 by apply Matrix.ext; intro i j; simp [spec,hd]]
    simp
  · simp [runBase,OpenSlot.axis]

theorem clip_term (d : Bool) (m : ℕ) :
    term (seed d m) = (2*(1+s)*m) • spec (runBase d) := by
  rw [term,spec_base,spec_axis,← mul_smul]
  cases d <;> simp [coeff,seed,Axis.label]

theorem top_step (d : Bool) (l : List Axis) :
    top (l.map (shift d)) * step s d = step s d * top l := by
  have he (x : Axis) : term (shift d x) * step s d = step s d * term x := by
    simp only [term,coeff,Axis.label,shift,nilp_step,smul_mul_assoc,mul_smul_comm,
      mul_assoc,(inverse d).2,mul_one]
  induction l with
  | nil => simp [top]
  | cons x l ih =>
    rw [List.map_cons,show top (shift d x :: _) = term (shift d x) * top (l.map (shift d)) from rfl,
      mul_assoc,ih,← mul_assoc,he,mul_assoc]
    rfl

theorem top_clip (l : List Cmd) :
    ∃ c : E, top (axes l) * spec (pencil (word 0 l)) = c • spec (clip l) := by
  induction l with
  | nil => exact ⟨1,by simp [axes,word,pencil,top,clip]⟩
  | cons x l ih =>
    obtain ⟨c,hc⟩ := ih
    cases x with
    | fixed d =>
      exact ⟨c,by rw [word,pencil_cons,map_mul,spec_step,axes,← mul_assoc,top_step,
        mul_assoc,hc,clip,map_mul,spec_step,mul_smul_comm]⟩
    | grow d m =>
      refine ⟨2*(1+s)*m*c,?_⟩
      rw [word,zero_mul,mul_zero,List.replicate_zero,List.nil_append,axes,
        show top (seed d m :: axes l) = term (seed d m) * top (axes l) from rfl,
        mul_assoc,hc,clip_term,clip,map_mul,smul_mul_assoc,mul_smul_comm,← mul_smul]

end
end Burau4.Compass.Cusp
