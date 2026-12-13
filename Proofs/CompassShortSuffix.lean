import Proofs.CompassShortArea

/-! A suffix of height at most three ending in Q has at most
three letters. Only three local coefficients are needed. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

private theorem next {w : List Bool} {d : Bool} (h : Below 3 (rightSide (d::w))) :
    (rightSide w 0 0).coeff 3 = 0 := by
  rw [rightSide,pencil_cons,mul_assoc,← rightSide] at h
  have he : (X * rightSide w 0 0).natDegree ≤ 3 := by
    cases d
    · simpa [step,Matrix.vecMul,dotProduct,Fin.sum_univ_three] using h.2.2
    · simpa [step,Matrix.vecMul,dotProduct,Fin.sum_univ_three] using h.2.1
  have hc := coeff_eq_zero_of_natDegree_lt
    (show (X * rightSide w 0 0).natDegree < 3+1 by omega)
  simpa only [coeff_X_mul] using hc

private theorem qq (d : Bool) : ¬ Below 3 (rightSide [d,false,false]) := by
  intro h
  have hh := next h
  have he : rightSide [false,false] 0 0 = X + X^2 + X^3 := by
    simp [rightSide,pencil,vec,step,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  norm_num [he,coeff_X,coeff_X_pow,coeff_one] at hh

private theorem ppq : ¬ Below 3 (rightSide [true,true,false]) := by
  intro h
  have hh := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_iff.mpr h.2.2)
  have he : X * rightSide [true,true,false] 2 0 = -(X^2 + X^3 + X^4) := by
    simp [rightSide,pencil,vec,step,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  norm_num [he,coeff_X_pow] at hh

private theorem qpq (d : Bool) : ¬ Below 3 (rightSide [d,false,true,false]) := by
  intro h
  have hh := next h
  have he : rightSide [false,true,false] 0 0 = -(1 + X + (X^2+X^2) + X^3) := by
    simp [rightSide,pencil,vec,step,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  norm_num [he,coeff_X,coeff_X_pow,coeff_one] at hh


theorem Below.short {m : List Bool} (h : Below 3 (rightSide (m++[false]))) : m.length ≤ 2 := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m e =>
    induction m using List.reverseRecOn with
    | nil => simp
    | append_singleton m d =>
      simp only [List.append_assoc,List.cons_append,List.nil_append] at h
      cases e
      · exact (qq d (Below.suffix (l := m) h)).elim
      cases d
      · induction m using List.reverseRecOn with
        | nil => simp
        | append_singleton m c =>
          simp only [List.append_assoc,List.cons_append,List.nil_append] at h
          exact (qpq c (Below.suffix (l := m) h)).elim
      · exact (ppq (Below.suffix (l := m) h)).elim

theorem MinimalLine.six {w : List Bool} (h : MinimalLine w) : 6 ≤ w.count false := by
  obtain ⟨i,hi⟩ := (carries_iff_phase _).mp h.returns
  have hh := h.returns.four (List.count_pos_iff.mpr h.hasQ) hi
  by_contra! hq
  have ht := h.returns.short (by omega) hi
  have hs := h.returns.height hi
  have hu : Below 3 (rightSide w) :=
    ⟨hs.1.trans (by omega),hs.2.1.trans (by omega),hs.2.2.trans (by omega)⟩
  have hl := counts w
  obtain ⟨m,rfl⟩ := h.ends (by omega)
  have := Below.short (m := false::m) hu
  simp only [List.length_cons,List.length_append,List.length_nil] at this hl
  omega

end
end Burau4.Compass.OpenSlot
