import Proofs.CompassRayCutoff

/-! The determinant fixes the scalar of a closed square.
Equality of entries also propagates past the width cutoff. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

theorem cube_injective {p q : ℤ[X]} (h : p^3 = q^3) : p = q := by
  apply Polynomial.funext
  intro r
  apply (show Odd 3 from ⟨1,rfl⟩).pow_injective
  simpa using congrArg (eval r) h

theorem det_squared (w : List Bool) :
    (pencil w ^ 2).det = X^((w.length + w.count true)*2) := by
  rw [Matrix.det_pow]
  induction w with
  | nil => simp [pencil]
  | cons d w ih =>
    rw [pencil_cons,Matrix.det_mul,mul_pow,ih]
    have he : (step (X : ℤ[X]) d).det^2 = X^((1 + d.toNat)*2) := by
      cases d <;> simp [step,Matrix.det_fin_three]; ring
    rw [he,← pow_add]
    congr 1
    cases d <;> simp <;> omega

theorem forced_scalar {w : List Bool} (hc : Closed w) {p : ℤ[X]}
    (he : pencil w ^ 2 = p • (1 : PM)) :
    pencil w ^ 2 = scalar (high w * 2) := by
  have hh := det_squared w
  rw [he,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at hh
  have hp : p = X^(high w*2) := by
    apply cube_injective
    rw [hh,← pow_mul]
    congr 1
    unfold Closed at hc
    unfold high
    omega
  rw [he,hp,scalar]

theorem Width.sub {d : ℕ} {f g : Bi} (h : Width d f) (hg : Width d g) : Width d (f-g) := by
  intro n
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (h n) (hg n))

theorem entry_eq_all {l : List Cmd} {k : ℕ} {i j a b : Fin 3} (hk : width l < 6*k)
    (h : pencil (word k l) i j = pencil (word k l) a b) (t : ℕ) :
    pencil (word t l) i j = pencil (word t l) a b := by
  have he (r : ℕ) (u v : Fin 3) : sample r (form l u v) =
      disc^slots l * pencil (word r l) u v := by
    change (sample r).mapMatrix (form l) u v = _
    rw [sample_form,Matrix.smul_apply,smul_eq_mul]
  have hw := (form_width l i j).sub (form_width l a b)
  have hh := hw.sample_zero hk (by rw [map_sub,he,he,h,sub_self])
  have ht := congrArg (sample t) (sub_eq_zero.mp hh)
  rw [he,he] at ht
  exact mul_left_cancel₀ (pow_ne_zero _ disc_ne) ht


theorem word_mod (l : List Cmd) (k t : ℕ) :
    (word k l).length % 6 = (word t l).length % 6 ∧
    (word k l).count true % 6 = (word t l).count true % 6 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons c l ih =>
    cases c with
    | fixed d => cases d <;> simp [word] <;> omega
    | grow d m => cases d <;> simp [word,List.count_replicate] <;> omega

theorem square_all {l : List Cmd} {k : ℕ} (hk : width l < 3*k)
    (h : Square (word k l)) (ho : (word k l).length % 2 = 1) (t : ℕ) :
    Square (word t l) ∧ (word t l).length % 2 = 1 := by
  have hw : width (l++l) < 6*k := by rw [width_append]; omega
  have hm := word_mod l k t
  have hc : Closed (word t l) := by have := h.closed; unfold Closed at *; omega
  refine ⟨⟨hc,by omega,?_⟩,by omega⟩
  apply forced_scalar hc (p := pencil (word t (l++l)) 0 0)
  rw [pow_two,← pencil_append,← word_append]
  have he : pencil (word k (l++l)) = scalar (high (word k l)*2) := by
    rw [word_append,pencil_append,← pow_two,h.eq]
  apply Matrix.ext; intro i j
  rw [Matrix.smul_apply,Matrix.one_apply]
  split
  · rename_i hij; subst j
    rw [smul_eq_mul,mul_one]
    exact entry_eq_all hw (by simp [he,scalar]) _
  · rename_i hij
    rw [smul_zero]
    exact entry_all hw (by simp [he,scalar,hij]) _

end
end Burau4.Compass.Ray
