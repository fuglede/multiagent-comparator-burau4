import Proofs.CompassFilter

/-! The scalar identities are invariant under moving the cut and
traversing the cycle in reverse. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

private theorem left_cancel {A B C : PM} (hd : A.det ≠ 0) (h : A * B = A * C) : B = C := by
  have he := congrArg (fun Z => A.adjugate * Z) h
  simp only [← mul_assoc,Matrix.adjugate_mul,smul_mul_assoc,one_mul] at he
  exact smul_right_injective PM hd he

theorem det_ne (l : List Bool) : (pencil l).det ≠ 0 := by
  induction l with
  | nil => simp [pencil]
  | cons d l ih =>
    rw [pencil_cons,Matrix.det_mul]
    apply mul_ne_zero _ ih
    cases d <;> simp [step,Matrix.det_fin_three]

theorem seam_det : seam.det ≠ 0 := by simp [seam,Matrix.det_fin_three]

theorem rot_sq {l r : List Bool} {a : ℕ} (h : pencil (l++r)^2 = scalar a) :
    pencil (r++l)^2 = scalar a := by
  apply left_cancel (det_ne l)
  rw [show pencil l * scalar a = scalar a * pencil l by simp [scalar]]
  rw [← h,pencil_append,pencil_append,pow_two,pow_two]
  simp only [mul_assoc]

theorem swapped_sq {l : List Bool} {a : ℕ} (h : pencil l ^ 2 = scalar (a*2))
    (ha : a ≤ l.length) : pencil (back l)^2 = scalar ((l.length-a)*2) := by
  have e : pencil l ^ 2 * seam * pencil (back l)^2 =
      (X^(l.length*2) : ℤ[X]) • seam := by
    rw [pow_two,pow_two,mul_assoc (pencil l),← mul_assoc, mul_assoc (pencil l),seam_path,
      mul_smul_comm,smul_mul_assoc,seam_path,← mul_smul,← pow_add,Nat.mul_two]
  apply left_cancel seam_det
  apply smul_right_injective PM (pow_ne_zero (a*2) (X_ne_zero (R := ℤ)))
  dsimp only
  rw [h,scalar,smul_mul_assoc,one_mul,smul_mul_assoc] at e
  rw [e,scalar,mul_smul_comm,mul_one,← mul_smul,← pow_add,
    show a*2+(l.length-a)*2 = l.length*2 by omega]

theorem count_back (l : List Bool) :
    (back l).count true + l.count true = l.length := by
  unfold back
  have he := List.count_map_of_injective l.reverse (!·) (by decide) false
  rw [show (!false) = true from rfl] at he
  rw [he,List.count_reverse]
  clear he
  induction l with
  | nil => rfl
  | cons d l ih => cases d <;> simp <;> omega

structure Square (l : List Bool) : Prop where
  closed : Closed l
  nonempty : 0 < l.length
  eq : pencil l ^ 2 = scalar (high l * 2)

theorem Square.backwards {l : List Bool} (h : Square l) : Square (back l) := by
  have hc := h.closed
  have hh : (back l).length = l.length := by simp [back]
  have hw := count_back l
  unfold Closed at hc
  refine ⟨?_,by rw [hh]; exact h.nonempty,?_⟩
  · unfold Closed; omega
  · rw [show high (back l) = l.length - high l by unfold high; omega]
    exact swapped_sq h.eq (by unfold high; omega)


theorem Square.rotate {l r : List Bool} (h : Square l) (hr : l ~r r) : Square r := by
  have he := hr.perm.length_eq
  have hw := hr.perm.count_eq true
  have hh : high r = high l := by simp [high,he,hw]
  refine ⟨?_,he ▸ h.nonempty,?_⟩
  · have hc := h.closed
    simpa [Closed,he,hw] using hc
  · rw [hh]
    have hk := h.eq
    obtain ⟨n,hn,rfl⟩ := List.isRotated_iff_mod.mp hr
    rw [List.rotate_eq_drop_append_take hn]
    exact rot_sq (by rwa [List.take_append_drop])

end
end Burau4.Compass
