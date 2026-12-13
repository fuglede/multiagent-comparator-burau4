import Proofs.CompassVertexPower

/-! Monomial eigenvalue rigidity in the vertex subgroup. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven Matrix

theorem color_data (d : Bool) (k : ℤ) :
    X (color d ^ k) 0 0 = T (-k) ∧ plane (X (color d ^ k)) = T k + 1 := by
  cases d
  · rw [show color false = axisGen from rfl,axis_matrix]
    exact ⟨rfl,rfl⟩
  have he : X (color true ^ k) * X crossGen⁻¹ = X crossGen⁻¹ * X (axisGen^(-k)) := by
    rw [color_true,generator,zpow_neg_one,zpow_one,← X_mul,mul_inv_cancel_right,X_mul]
  have hl : X (color true ^ k) 0 0 = T (-k) := by
    rw [color_matrix,Matrix.mul_apply,Fin.sum_univ_three]
    simp [refl,diagonalStep,Matrix.mul_apply,Fin.sum_univ_three]
  have ht := trace_eq he
  rw [Matrix.trace_fin_three,hl,add_assoc,Matrix.trace_fin_three,axis_matrix,diagonalStep,
    Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,neg_neg] at ht
  change T (-k) + plane (X (color true ^ k)) = T k + T (-k) + 1 at ht
  rw [add_comm (T k),add_assoc] at ht
  exact ⟨hl,add_left_cancel ht⟩

theorem pure {d : Bool} {i k p : ℤ} (h : Split (color d ^ i) k p) :
    i = k ∧ (p=0 ∨ p=k) := by
  obtain ⟨e,t⟩ := color_data d i
  have hi := neg_injective (T_inj (e.symm.trans h.line))
  subst i
  have he := congrArg (mom 2) (t.symm.trans h.trace)
  simp [mom_t,m_two] at he
  have hh : p*(p-k) = 0 := by nlinarith
  exact ⟨rfl,by simpa only [mul_eq_zero,sub_eq_zero] using hh⟩

theorem classify {f : F2} {k p : ℤ} (a : f ∈ H) (hn : f ≠ 1) (h : Split f k p) :
    k ≠ 0 ∧ (((p=0 ∨ p=k) ∧ ∃ d, Related f (color d ^ k)) ∨
      ((p= -k ∨ p=2*k) ∧ ∃ n : ℤ, k=2*n ∧ Related f (loop ^ n))) := by
  rcases normal a hn with ⟨d,i,hi,r⟩ | ⟨l,hl,b,r⟩
  · obtain ⟨rfl,hp⟩ := pure (h.of_related a (H.zpow_mem (color_mem _) i) r)
    exact ⟨hi,.inl ⟨hp,d,r⟩⟩
  have he := h.of_related a (prod_mem l) r
  obtain ⟨e,t⟩ := he
  rw [b.matrix,blocks_line] at e
  rw [b.matrix] at t
  have hs := neg_injective (T_inj e)
  obtain ⟨hu,hp⟩ := flat b.no_zero (by simpa [runs] using hl) hs t
    (h.gap (vertex_of_mem a))
  obtain ⟨n,hs',hr⟩ := powers b hu
  have hk := hs.symm.trans hs'
  refine ⟨?_,.inr ⟨hp,n,hk,r.trans hr⟩⟩
  intro hz
  obtain ⟨x,_,e⟩ := r.trans hr
  exact hn (by simpa [show n=0 by omega] using e)

end
end Burau4.Compass.Signal.Band.Spectrum
