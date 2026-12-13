import Proofs.CompassPivotImages

/-! The ordered pair of line images determines the entire word matrix up to a forced scalar. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

variable {u v : List Bool}

theorem relative_scalar (hp : sameLine u v true) (hq : sameLine u v false) :
    ∃ k, relative u v = scalar k :=
  rigidity (A := relative u v) (fixes_axis (u := u) (v := v) (d := true) hp.fixes)
    (fixes_axis (u := u) (v := v) (d := false) hq.fixes)
    ((controlled_pull v).mul (controlled_word u)) ((cycles_pull v).mul (cycles_word u))

theorem unscale {k : ℕ} (h : relative u v = scalar k) :
    Match.lift (v.length+1) (pencil u) = Match.lift k (pencil v) := by
  have he := congrArg (fun Z => pencil v * Z) h
  change pencil v * (Match.pull v * pencil u) = pencil v * scalar k at he
  rwa [← mul_assoc,Match.unpull,Match.right_lift,one_mul,scalar,mul_smul_comm,mul_one] at he

theorem shift {i j : ℕ} (h : Match.lift i (pencil u) = Match.lift j (pencil v)) :
    3*i + (u.length+u.count true) = 3*j + (v.length+v.count true) := by
  have he := congrArg (fun A : PM => (A^2).det) h
  have hh (n : ℕ) (w : List Bool) :
      (Match.lift n (pencil w)^2).det = X^((3*n + (w.length+w.count true))*2) := by
    rw [Match.lift,smul_pow,Matrix.det_smul,Fintype.card_fin,Ray.det_squared,
      ← pow_mul,← pow_mul,← pow_add]
    congr 1
    ring
  rw [hh,hh] at he
  have hn := congrArg natDegree he
  rw [natDegree_X_pow,natDegree_X_pow] at hn
  omega

theorem pair_normalized (hp : sameLine u v true) (hq : sameLine u v false) :
    Match.lift (high v) (pencil u) = Match.lift (high u) (pencil v) := by
  obtain ⟨k,hk⟩ := relative_scalar hp hq
  have hd := shift (unscale hk)
  have he : high u + (v.length+1) = high v + k := by unfold high; omega
  apply Match.pop (k := v.length+1)
  rw [he,Match.lift_add,Match.lift_add _ k,unscale hk]

theorem sameLine_of_scale {i j : ℕ}
    (h : Match.lift i (pencil u) = Match.lift j (pencil v)) (d : Bool) : sameLine u v d := by
  refine ⟨X^i,X^j,pow_ne_zero _ X_ne_zero,pow_ne_zero _ X_ne_zero,?_⟩
  rw [← smul_mul_assoc,← smul_mul_assoc]
  exact congrArg (· * OpenSlot.vec d) h

theorem pair_iff :
    (sameLine u v true ∧ sameLine u v false) ↔
      Match.lift (high v) (pencil u) = Match.lift (high u) (pencil v) :=
  ⟨fun h => pair_normalized h.1 h.2,fun h => ⟨sameLine_of_scale h _,sameLine_of_scale h _⟩⟩

theorem faithful_iff_pair :
    Faithful ↔ ∀ u v, sameLine u v true → sameLine u v false → u = v := by
  refine ⟨fun hf _ _ hp hq => projective hf (pow_ne_zero _ X_ne_zero) (pair_normalized hp hq),
    fun h => faithful_iff_free_monoid.mpr ?_⟩
  intro u v he
  have hh := sameLine_of_scale (congrArg (Match.lift 0) he)
  exact h u v (hh _) (hh _)

end
end Burau4.Compass.Pivot
