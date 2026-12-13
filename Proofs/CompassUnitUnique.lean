import Proofs.CompassUnitHead

/-! At the minimum possible total gain, strict growth at one end suffices for arbitrary signs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess
noncomputable section

open NormalizedReflectionFrame

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}

theorem uniform.success (a : uniform b w) : succeeds b w=true := by
  induction w with
  | nil => rfl
  | cons p w ih => exact extend_rise (ih a.tail) a.higher

theorem uniform.gain_eq (a : uniform b w) : Excess.gain b w=w.length := by
  induction w with
  | nil => simp [Excess.gain]
  | cons p w ih =>
    have t := ih a.tail
    rw [Excess.gain] at t ⊢
    rw [a [] p w rfl,List.length_cons]
    omega

theorem uniform_of_tight (a : succeeds b w=true) (l : Excess.gain b w ≤ w.length) :
    uniform b w := by
  induction w with
  | nil => intro _ _ _ e; simp at e
  | cons p w ih =>
    have c := succeeds_tail a
    have d := length_le c
    have t := rises a
    rw [Excess.gain,List.length_cons] at l
    rw [Excess.gain] at d
    rintro (_|⟨r,u⟩) i v e
    · cases e; omega
    exact ih c (by rw [Excess.gain]; omega) u i v (List.cons.inj e).2

theorem uniform_iff : uniform b w ↔ succeeds b w=true ∧ Excess.gain b w=w.length :=
  ⟨fun a => ⟨a.success,a.gain_eq⟩,fun a => uniform_of_tight a.1 a.2.le⟩

theorem uniform.unique (a : uniform b v) (c : uniform b w)
    (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons q w => exact ((above_empty c.success).ne (same_height e _)).elim
  | cons p v ih =>
    cases w with
    | nil => exact ((above_empty a.success).ne (same_height e.symm _)).elim
    | cons q w =>
      have t := a.head c e
      subst q
      obtain ⟨i,d⟩ := p
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih a.tail c.tail (output_cancel _ e))

theorem uniform.longest (a : uniform b v) (c : succeeds b w=true)
    (e : output (Y v)=output (Y w)) (l : v.length ≤ w.length) : v=w := by
  apply a.unique _ e
  apply uniform_of_tight c
  rw [← Nat.cast_le (α:=ℤ)] at l
  have t := a.gain_eq
  rw [Excess.gain,same_height e] at t
  exact t.trans_le l



theorem uniform.end_unique {m n : ℤ} (a : uniform b v) (c : uniform b w)
    (e : rho (foldFree (Y v*crossGen^m))=rho (foldFree (Y w*crossGen^n))) :
    v=w ∧ m=n := by
  have t := output_equal e
  rw [output_end,output_end] at t
  obtain rfl := a.unique c t
  rw [map_mul,map_mul,map_mul,map_mul,mul_right_inj] at e
  exact ⟨rfl,Gate.same_power (congrArg value (rho_eq.mpr e))⟩

theorem uniform.no_cut (a : uniform b v) (c : succeeds b (reverseSigns w)=true)
    (h : Flank.Kernel (v++w)) : w.length<v.length := by
  by_contra! l
  have g : v.length ≤ (reverseSigns w).length := by
    apply le_trans l
    clear l h c
    induction w with
    | nil => exact le_rfl
    | cons p w ih => obtain ⟨i,d⟩ := p; simp [reverseSigns]; omega
  have t := a.longest c (cut_output h) g
  apply h.1
  rw [Y_append,t,Y_reverse,inv_mul_cancel]
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
