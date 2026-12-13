import Proofs.CompassScan
import Proofs.CompassFinite

/-! The P update is a signed permutation about (1,-1,1). Only Q can
increase the radius about that point. This bounds the moment quadratically
in the minority and hence bounds the whole length of a potential square. -/
namespace Burau4.Compass
noncomputable section

theorem coord_bounds (r : List Bool) :
    let b := 2 * (r.count false : ℤ)
    (1-b ≤ coord r 0 ∧ coord r 0 ≤ 1+b) ∧
    (-1-b ≤ coord r 1 ∧ coord r 1 ≤ -1+b) ∧
    (1-b ≤ coord r 2 ∧ coord r 2 ≤ 1+b) := by
  induction r with
  | nil => norm_num [coord,show pencil [] = 1 from rfl,projector]
  | cons d r ih =>
    cases d
    · obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (coord_q r) |>.imp_right Prod.mk.inj
      simp [ha,hb,hc]
      omega
    · obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (coord_p r) |>.imp_right Prod.mk.inj
      simp [ha,hb,hc]
      omega

theorem moment_bound (r : List Bool) :
    moment r ≤ ((r.count false : ℤ) - 1)^2 := by
  induction r with
  | nil => simpa [scanMoment] using le_of_eq (congrArg (fun s => s.2.2.2) (scanMoment_spec [])).symm
  | cons d r ih =>
    cases d
    · have he := (coord_bounds r).2.2.1
      rw [moment_q,List.count_cons_self,Nat.cast_succ]
      linarith
    · simpa [moment_p] using ih

theorem Square.quadratic {r : List Bool} (h : Square r) :
    2*r.length + 5*r.count false ≤ 3*(r.count false)^2 := by
  have he := Square.moment_gap (r := r) (n := 0) h
  have hh := moment_bound r
  have hc : (r.count false : ℤ) + r.count true = r.length := by exact_mod_cast counts r
  have : 2*(r.length : ℤ) + 5*r.count false ≤ 3*(r.count false : ℤ)^2 := by
    linarith
  exact_mod_cast this

theorem Square.quadratic_minority {r : List Bool} (h : Square r) :
    2*r.length + 5*minority r ≤ 3*(minority r)^2 := by
  unfold minority
  rcases min_choice (r.count false) (r.count true) with he|he <;> rw [he]
  · exact h.quadratic
  · have hh := h.flip_dir.quadratic
    rwa [(flip_counts _).1,show (flip r).length = r.length from List.length_map _] at hh

end
end Burau4.Compass
