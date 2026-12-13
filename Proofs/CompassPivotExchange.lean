import Proofs.CompassPivotCross

/-! Simultaneously exchanging both lines is equivalent to realizing the seam, up to scale. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


def exchange (w : List Bool) := ∀ d : Bool, Match.sends w d (!d)

theorem seam_cycles : cycles seam := by
  have he : atOnePoly seam = !![-1,-2,-2;0,1,0;0,0,1] := by
    change seam.map (evalRingHom 1) = _
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [seam]
  refine ⟨0,?_⟩
  rw [he]
  decide

theorem seam_controlled : controlled seam := by
  refine ⟨6,seam.det,?_⟩
  simp [seam,det_fin_three]
  ring

variable {w : List Bool}

theorem exchange.forced (h : exchange w) : ∃ k, seam * pencil w = scalar k := by
  have hc (d : Bool) : Commute (OpenSlot.axis d) (seam * pencil w) := by
    have hg : OpenSlot.axis d * seam = seam * OpenSlot.axis (!d) := by simpa using seam_axis (!d)
    rw [Commute,SemiconjBy,← mul_assoc,hg,mul_assoc,show OpenSlot.axis (!d) * pencil w =
      pencil w * OpenSlot.axis d from h d,mul_assoc]
  exact rigidity (hc true) (hc false) (seam_controlled.mul (controlled_word w))
    (seam_cycles.mul (cycles_word w))

theorem exchange_iff :
    exchange w ↔ ∃ k, seam * pencil w = scalar k := by
  refine ⟨exchange.forced,?_⟩
  rintro ⟨k,hk⟩ d
  rw [Match.sends,← seam_cancel,← mul_assoc,← seam_axis (!d),Bool.not_not]
  rw [mul_assoc,hk,← mul_assoc,hk,scalar,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]

theorem exchange_iff_seam :
    exchange w ↔ ∃ m, pencil w = Match.lift m seam := by
  rw [exchange_iff]
  constructor
  · rintro ⟨k,hk⟩
    have he := congrArg (fun Z => seam * Z) hk
    rw [← mul_assoc,seam_squared,scalar,scalar,smul_mul_assoc,one_mul,mul_smul_comm,mul_one] at he
    have hh := congrArg (fun Z : PM => Z 0 1) he
    rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at hh
    have hn : 2 ≤ k := by
      by_contra! h
      interval_cases k
      · have := congrArg (fun p : ℤ[X] => eval 0 p) hh
        simp [seam] at this
      · have := congrArg (fun p : ℤ[X] => p.coeff 1) hh
        simp [seam,pow_two,mul_assoc,coeff_X_mul] at this
    refine ⟨k-2,?_⟩
    apply smul_right_injective PM (pow_ne_zero 2 (X_ne_zero (R := ℤ)))
    dsimp only
    rw [he,Match.lift,← mul_smul,← pow_add,Nat.add_sub_of_le hn]
  · rintro ⟨m,hm⟩
    exact ⟨m+2,by rw [hm,Match.left_lift,seam_squared,scalar,scalar,Match.lift,← mul_smul,pow_add]⟩

end
end Burau4.Compass.Pivot
