import Proofs.CompassRayWidth

/-! A single specialization beyond the width cutoff is already
decisive. The zero then holds on every sample, including k = 0. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

variable {l : List Cmd} {k : ℕ} {i j : Fin 3}

theorem form_zero_iff (hk : width l < 6*k) : form l i j = 0 ↔ pencil (word k l) i j = 0 := by
  have he : sample k (form l i j) = disc^slots l * pencil (word k l) i j := by
    change (sample k).mapMatrix (form l) i j = _
    rw [sample_form,Matrix.smul_apply,smul_eq_mul]
  constructor
  · intro h
    rw [h,map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ disc_ne)
  · intro h
    apply (form_width l i j).sample_zero hk
    rw [he,h,mul_zero]

theorem entry_all (hk : width l < 6*k) (h : pencil (word k l) i j = 0) (t : ℕ) :
    pencil (word t l) i j = 0 := by
  have he : (sample t).mapMatrix (form l) i j = 0 :=
    (congrArg (sample t) ((form_zero_iff hk).mpr h)).trans (map_zero _)
  rw [sample_form,Matrix.smul_apply,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ disc_ne)

theorem entry_flat (hk : width l < 6*k) (h : pencil (word k l) i j = 0) : flat l := by
  apply flat_of_infinite l i j
  exact Set.infinite_univ.mono fun t _ => entry_all hk h t

theorem entry_bound (hn : ¬ flat l) (h : pencil (word k l) i j = 0) :
    6*k ≤ width l := le_of_not_gt (fun hk => hn (entry_flat hk h))

theorem slots_append (l r : List Cmd) : slots (l++r) = slots l + slots r := by
  induction l with
  | nil => simp [slots]
  | cons c l ih => cases c <;> simp [slots,ih]; omega

theorem width_append (l r : List Cmd) : width (l++r) = width l + width r := by
  rw [width,word_append,slots_append,List.length_append,width,width]
  omega

theorem square_bound (hn : ¬ flat (l++l)) (h : Square (word k l)) :
    3*k ≤ width l := by
  have he : pencil (word k (l++l)) 0 1 = 0 := by
    rw [word_append,pencil_append,← pow_two,h.eq]
    simp [scalar]
  have := entry_bound hn he
  rw [width_append] at this
  omega

end
end Burau4.Compass.Ray
