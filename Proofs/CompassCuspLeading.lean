import Proofs.CompassCuspCancel

/-! The product of consecutive distinct nilpotents has full support, even after all fixed letters are restored. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section


def top (l : List Axis) := (l.map term).prod

theorem top_rep (x : Axis) (l : List Axis) (hr : reduced (x::l)) :
    ∃ (v : V) (b : E), Orbit v ∧ b ≠ 0 ∧ top (x::l) = b • vecMulVec x.v (dual v) := by
  induction l generalizing x with
  | nil =>
    have hc : coeff x ≠ 0 :=
      mul_ne_zero (by decide) (Int.cast_ne_zero.mpr (hr.1 _ (by simp)))
    exact ⟨_,_,x.orbit,hc,by simp [top,term,Axis.label,nilp]⟩
  | cons y l ih =>
    have hc : coeff x ≠ 0 :=
      mul_ne_zero (by decide) (Int.cast_ne_zero.mpr (hr.1 _ (by simp)))
    obtain ⟨v,b,hv,hb,he⟩ := ih y ⟨fun z hz => hr.1 z (List.mem_cons_of_mem _ hz),hr.2.tail⟩
    have hn := x.orbit.pair y.orbit (List.isChain_cons_cons.mp hr.2).1
    refine ⟨v,coeff x * (b * (dual x.v ⬝ᵥ y.v)),hv,mul_ne_zero hc (mul_ne_zero hb hn),?_⟩
    rw [show top (x::y::l) = term x * top (y::l) from rfl,he,term,Axis.label,nilp,smul_mul_assoc,
      mul_smul_comm,vecMulVec_mul_vecMulVec,vecMulVec_smul,← mul_smul,← mul_smul,mul_assoc]

theorem row_word (v : V) (w : List Bool) (h : full v) : full (v ᵥ* spec (pencil w)) := by
  induction w generalizing v with
  | nil => simpa [pencil] using h
  | cons d w ih =>
    rw [pencil_cons,map_mul,spec_step,← vecMul_vecMul]
    exact ih _ (row_live _ _ h)

theorem top_ne {l : List Axis} (hr : reduced l) (hn : l ≠ []) (w : List Bool) (i j : Fin 3) :
    (top l * spec (pencil w)) i j ≠ 0 := by
  obtain _|⟨x,l⟩ := l
  · contradiction
  obtain ⟨v,b,hv,hb,he⟩ := top_rep x l hr
  rw [he,smul_mul_assoc,vecMulVec_mul,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  exact mul_ne_zero hb (mul_ne_zero (x.orbit.full.1 i).ne (row_word _ _ hv.full.2 j).ne)

end
end Burau4.Compass.Cusp
