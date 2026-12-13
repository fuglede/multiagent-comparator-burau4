import Proofs.CompassBandUnique

/-! A nonzero signed penalty makes both vertex factors in a double coset recoverable. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

theorem word_base (v : Walk) : V (Y v) = 1 := by
  induction v with
  | nil => rw [show Y [] = 1 from map_one exchange,V_one]
  | cons p v ih =>
    obtain ⟨i,d⟩ := p
    rw [Y_cons,V_mul,gen_value,ih,one_mul]

theorem word_projection (v : Walk) :
    D (Y v) 1 0 + D (Y v) 2 0 = 3 * signed penalty v := by
  induction v with
  | nil => rw [show Y [] = 1 from map_one exchange,D_one]; rfl
  | cons p v ih =>
    obtain ⟨i,d⟩ := p
    rw [Y_cons,D_mul,word_base,gen_value,one_mul,mul_one,Matrix.add_apply,Matrix.add_apply,
      add_add_add_comm,gen_projection,ih]
    cases d
    · rw [signed_neg,sign,penalty]; simp; ring
    · rw [signed_pos,sign,penalty]; simp; ring

theorem double_unique {v p q r s : Walk} (h : signed penalty v ≠ 0)
    (hp : Central p) (hq : Central q) (hr : Central r) (hs : Central s)
    (he : folded (Y (p ++ v ++ q)) = folded (Y (r ++ v ++ s))) :
    p = r ∧ q = s := by
  rw [Y_append,Y_append,Y_append,Y_append,map_mul,map_mul,map_mul,map_mul] at he
  have hh : folded ((Y r)⁻¹ * Y p) * folded (Y v) = folded (Y v) * folded (Y s * (Y q)⁻¹) := by
    rw [map_mul,map_inv,map_mul (f := folded) (Y s),map_inv]
    apply mul_right_cancel (b := folded (Y q))
    simp only [mul_assoc,inv_mul_cancel,mul_one]
    rw [mul_assoc,mul_assoc] at he
    rw [he,inv_mul_cancel_left]
  have hx : X ((Y r)⁻¹ * Y p) * X (Y v) = X (Y v) * X (Y s * (Y q)⁻¹) := by
    rw [← X_mul,← X_mul,X,X,map_mul,map_mul folded (Y v),hh]
  have ht := trivial ((inside hr.inside).2.1.mul (inside hp.inside).1)
    ((inside hs.inside).1.mul (inside hq.inside).2.1) (word_base v)
    (by rw [word_projection]; exact mul_ne_zero (by decide) h) hx
  rw [map_mul,map_inv,inv_mul_eq_one] at ht
  rw [ht] at he
  exact ⟨hp.unique hr ht.symm,hq.unique hs (mul_left_cancel he)⟩

end
end Burau4.Compass.Signal.Band
