import Proofs.CompassModesPairs

/-! Adjoin a translation to a periodic family by rewriting in the source free group. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section


variable {α : Type}

def translation : FreeGroup (Option α) := FreeGroup.of none

def copies : FreeGroup (ℤ × α) →* FreeGroup (Option α) :=
  FreeGroup.lift fun d => translation^(-d.1)*FreeGroup.of (some d.2)*translation^d.1

theorem translate (k : ℤ) (x : FreeGroup (ℤ × α)) :
    ∃ y : FreeGroup (ℤ × α), translation^k*copies x = copies y*translation^k := by
  let shift : FreeGroup (ℤ × α) →* FreeGroup (ℤ × α) :=
    FreeGroup.lift fun d => FreeGroup.of (d.1-k,d.2)
  let move := ((MulAut.conj ((translation : FreeGroup (Option α))^k)).toMonoidHom.comp copies)
  have f : ∀ d : ℤ × α, move (FreeGroup.of d) = (copies.comp shift) (FreeGroup.of d) := by
    rintro ⟨i,a⟩
    simp only [move,MonoidHom.comp_apply,copies,shift,FreeGroup.lift_apply_of,
      MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
    group
  have t : move x = copies (shift x) :=
    (FreeGroup.lift_unique (f:=fun d => copies.comp shift (FreeGroup.of d)) move f).trans
      (FreeGroup.lift_unique (copies.comp shift) (fun _ => rfl)).symm
  refine ⟨shift x,?_⟩
  change translation^k * copies x * (translation^k)⁻¹ = _ at t
  exact mul_inv_eq_iff_eq_mul.mp t

theorem rewrite_source (w : FreeGroup (Option α)) :
    ∃ (x : FreeGroup (ℤ × α)) (k : ℤ), w = copies x * translation^k := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨1,0,by simp⟩
  | of a =>
    cases a with
    | none => exact ⟨1,1,by simp [translation]⟩
    | some a => exact ⟨FreeGroup.of (0,a),0,by simp [copies]⟩
  | inv_of a h =>
    obtain ⟨x,k,t⟩ := h
    obtain ⟨y,e⟩ := translate (-k) x⁻¹
    exact ⟨y,-k,by rw [t,_root_.mul_inv_rev,← zpow_neg,← map_inv,e]⟩
  | mul u v a b =>
    obtain ⟨x,k,rfl⟩ := a
    obtain ⟨y,l,rfl⟩ := b
    obtain ⟨z,t⟩ := translate k y
    exact ⟨x*z,k+l,by rw [map_mul,zpow_add,mul_assoc,← mul_assoc (translation^k),t]; group⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
