import Proofs.CompassCuspChain

/-! A line return forces an exact polynomial identity for the clipped product. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width)
open OpenSlot (Carries)

theorem axis_degree (d : Bool) (i j : Fin 3) : (OpenSlot.axis d i j).natDegree ≤ 2 := by
  have hw : Ray.WidthM 2 (Ray.insertX (OpenSlot.axis d)) := by
    cases d
    · exact Ray.qLine_width
    · exact Ray.projector_width
  have he := hw i j 0
  rwa [show Ray.insertX (OpenSlot.axis d) i j = Polynomial.C (OpenSlot.axis d i j) from rfl,coeff_C_zero] at he

theorem clip_intertwine {l : List Cmd} {d : Bool}
    (h : Carries (expand l) d) (hl : large (width l + 3) l) :
    projector * clip l = clip l * OpenSlot.axis d := by
  obtain ⟨c,ht⟩ := cut hl
  apply Matrix.ext
  intro i j
  have hu := ((Trunc.refl _ projector).mul ht).entry i j
  have hv := (ht.mul (Trunc.refl _ (OpenSlot.axis d))).entry i j
  rw [mul_smul_comm,h.intertwine,← smul_mul_assoc] at hu
  have he := dvd_sub hv hu
  rw [sub_sub_sub_cancel_left] at he
  apply sub_eq_zero.mp
  refine clip_small (n := width l + 3) (g := 0) ?_ ?_ (dvd_zero _)
  · have ha := OpenSlot.prod_degree (axis_degree true) (clip_degree l) i j
    change ((projector * clip l) i j).natDegree ≤ _ at ha
    have hb := OpenSlot.prod_degree (clip_degree l) (axis_degree d) i j
    exact (natDegree_sub_le _ _).trans_lt (by omega)
  · rw [zero_sub,dvd_neg]; exact he


theorem spec_factor {l : List Cmd} (hn : 0 < Ray.slots l) :
    ∃ v w : V, spec (clip l) = vecMulVec v w := by
  induction l with
  | nil => contradiction
  | cons c l ih =>
    cases c with
    | fixed d =>
      obtain ⟨v,w,he⟩ := ih hn
      rw [clip,map_mul,he,mul_vecMulVec]
      exact ⟨_,_,rfl⟩
    | grow d m =>
      rw [clip,map_mul,spec_base,spec_axis,nilp,← vecMulVec_smul,vecMulVec_mul]
      exact ⟨_,_,rfl⟩

theorem transfer_zero {A B R : M} (hs : A*A = 0)
    (hf : ∃ v w : V, B = vecMulVec v w) (h : A*B = B*R) : A*B = 0 := by
  have hz : A*B*R = 0 := by rw [mul_assoc,← h,← mul_assoc,hs,zero_mul]
  obtain ⟨v,w,rfl⟩ := hf
  apply Matrix.ext; intro i j
  have he := congrArg (fun Z : M => Z i j) hz
  have hu := congrArg (fun Z : M => Z i j) h
  simp only [mul_vecMulVec,vecMulVec_mul,vecMulVec_apply,Matrix.zero_apply] at he hu ⊢
  rcases mul_eq_zero.mp he with hi|hj
  · rw [hi,zero_mul]
  · rw [hu,hj,mul_zero]
end
end Burau4.Compass.Cusp
