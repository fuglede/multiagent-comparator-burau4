import Proofs.CompassPivotJoin

/-! An exact correspondence between two paths from opposite branches and one word exchanging seed lines. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


theorem relative_axis_iff (l r : List Bool) (d : Bool) :
    sameLine l r d ↔ Commute (OpenSlot.axis d) (relative l r) := by
  refine ⟨fun h => fixes_axis (d := d) h.fixes,fun h => ?_⟩
  rw [sameLine_iff,← Match.off_iff (relative_norm _ _),
    Match.part,ite_eq_right (by decide),sub_mul,smul_mul_assoc,one_mul,
    ← mul_assoc,h.eq,mul_assoc,Match.on_seed,mul_smul_comm,sub_self]

theorem seam_cancel {A B : PM} : seam * A = seam * B ↔ A = B := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have he := congrArg (fun Z => seam * Z) h
  rw [← mul_assoc,← mul_assoc,seam_squared,scalar,smul_mul_assoc,one_mul,
    smul_mul_assoc,one_mul] at he
  exact smul_right_injective PM (pow_ne_zero _ X_ne_zero) he

theorem join_iff (a : Bool) (l r : List Bool) (d : Bool) :
    Match.sends (join a l r) d (!d) ↔ sameLine ((!a)::l) (a::r) d := by
  rw [relative_axis_iff,seam_join]
  have he : OpenSlot.axis d * seam = seam * OpenSlot.axis (!d) := by simpa using seam_axis (!d)
  change _ ↔ _ * Match.lift _ _ = Match.lift _ _ * _
  rw [Match.left_lift,Match.right_lift,← mul_assoc,he,mul_assoc,mul_assoc,Match.lift,
    Match.lift,(smul_right_injective PM (pow_ne_zero _ X_ne_zero)).eq_iff,seam_cancel]
  rfl

theorem erase_cross {w : List Bool} (h : Match.sends w true false) :
    pencil (OpenSlot.cube false ++ w ++ OpenSlot.cube true) = (X^3 : ℤ[X]) • pencil w := by
  have he : qLine * pencil w = pencil w * projector := h
  have hg : qLine * pencil w * projector = disc • (pencil w * projector) := by
    rw [he,mul_assoc,proj_square,mul_smul_comm]
  have hq : step X false ^ 3 = 1 - (1+X : ℤ[X]) • qLine := by
    simp [q_three,qLine,sub_eq_add_neg]
  rw [pencil_append,pencil_append,OpenSlot.cube_eq,OpenSlot.cube_eq,p_cube,hq]
  simp only [scalar,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,hg]
  rw [he]
  unfold disc
  module

theorem faithful_iff_cross (d : Bool) :
    Faithful ↔ ∀ w, ¬ Match.sends w d (!d) := by
  constructor
  · intro hf w h
    cases d
    · have he : OpenSlot.Carries w false := (Match.sends_iff w false true).mp h
      exact he.unfaithful (.inl rfl) hf
    · have hh := projective hf (a := 1) (b := X^3) (l := OpenSlot.cube false ++ w ++ OpenSlot.cube true)
        (r := w) one_ne_zero ((one_smul _ _).trans (erase_cross h))
      have := congrArg List.length hh
      simp [OpenSlot.cube] at this
      omega
  · intro h
    apply faithful_iff_disjoint.mpr
    intro l r e
    exact h _ ((join_iff false l r d).mpr (sameLine_of_scale (congrArg (Match.lift 0) e) d))

end
end Burau4.Compass.Pivot
