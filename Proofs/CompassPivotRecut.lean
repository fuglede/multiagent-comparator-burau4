import Proofs.CompassPivotShort

/-! Two matching end letters can be merged into one opposite letter. The resulting product is scalar. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


theorem step_cancel {A B : PM} (d : Bool) : step X d * A = step X d * B ↔ A = B := by
  simpa only [pencil,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
    (OpenSlot.cancel_prefix (A := A) (B := B) [d])

theorem right_step_cancel {A B : PM} (d : Bool) : A * step X d = B * step X d ↔ A = B := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have hh := congrArg (fun Z => Z * (step X d).adjugate) h
  simp only [mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_one] at hh
  have hd : (step (X : ℤ[X]) d).det ≠ 0 := by simpa [pencil] using det_ne [d]
  exact smul_right_injective PM hd hh

theorem seam_right {A B : PM} : A * seam = B * seam ↔ A = B := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have he := congrArg (fun Z => Z * seam) h
  rw [mul_assoc,mul_assoc,seam_squared,scalar,mul_smul_comm,mul_one,
    mul_smul_comm,mul_one] at he
  exact smul_right_injective PM (pow_ne_zero _ X_ne_zero) he

def wrap (a : Bool) (s : List Bool) := a::(s++[a])

theorem merge_iff (s : List Bool) (a : Bool) (k : ℕ) :
    pencil (wrap a s) = Match.lift k seam ↔ pencil (s++[!a]) = scalar (k+(!a).toNat) := by
  rw [← seam_right,← right_step_cancel a,wrap,pencil_cons,pencil_append,pencil_cons,
    show pencil [] = 1 from rfl,mul_one,mul_assoc _ seam,Match.right_lift,seam_squared,
    Match.right_lift,scalar,smul_mul_assoc,one_mul,mul_assoc,mul_assoc,
    ← mul_assoc (step X a) seam,seam_pair,mul_smul_comm,mul_smul_comm,Match.lift,
    ← mul_smul,← pow_add,pencil_append,pencil_cons,show pencil [] = 1 from rfl,mul_one]
  rw [show k+2 = 1+a.toNat + (k+(!a).toNat) by cases a <;> simp <;> omega,pow_add _ (1+a.toNat),
    mul_smul,(smul_right_injective PM (pow_ne_zero _ X_ne_zero)).eq_iff]
  rw [← step_cancel (A := pencil s * step X (!a)) a,scalar,mul_smul_comm,mul_one]



theorem scalar_rotate {l r : List Bool} (hr : l ~r r) {k : ℕ} (h : pencil l = scalar k) :
    pencil r = scalar k := by
  obtain ⟨n,hn,rfl⟩ := List.isRotated_iff_mod.mp hr
  rw [List.rotate_eq_drop_append_take hn]
  apply (OpenSlot.cancel_prefix (l.take n)).mp
  rw [pencil_append,← mul_assoc,← pencil_append,List.take_append_drop,h,scalar,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one]

variable {a : Bool} {s r : List Bool}

theorem Least.recut (h : Least (wrap a s)) (hr : (s++[!a]) ~r (r++[!a])) :
    Least (wrap a r) := by
  have hp := hr.perm.count_eq true
  have hq := hr.perm.count_eq false
  have hl := hr.perm.length_eq
  have hf := h.fixed
  simp only [List.count_append,List.length_append,add_left_inj] at hp hq hl
  have hn : near (wrap a r) := by
    simpa [wrap,near,List.count_cons,hp,hq] using hf
  have he := (merge_iff s a _).mp (h.fixed.seam_of_exchange h.swap)
  have ht := (merge_iff r a _).mpr (scalar_rotate hr he)
  refine ⟨hn,exchange_iff_seam.mpr ⟨_,ht⟩,?_⟩
  simpa only [wrap,List.length_cons,List.length_append,hl] using h.shortest
end
end Burau4.Compass.Pivot
