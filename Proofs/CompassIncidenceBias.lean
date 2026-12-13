import Proofs.CompassIncidenceBudget

/-! Integral constraints on a word before attempting the orbit descent. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven Matrix

theorem word_bias (w : Walk) :
    D (Y w) 2 0 = -2*signed bias w - 3*signed penalty w := by
  induction w with
  | nil => rw [show Y []=1 from map_one exchange,D_one]; rfl
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    rw [Y_cons,D_mul,word_base,gen_value,one_mul,mul_one,Matrix.add_apply,ih,gen_bottom]
    cases d
    · rw [signed_neg,signed_neg,sign,bias,penalty]; simp; ring
    · rw [signed_pos,signed_pos,sign,bias,penalty]; simp; ring

def curvature (w : Walk) := mom 2 (cut (Y w))

theorem moments {w : Walk} {k : ℤ} (h : Local (vec (Y w)) k) :
    signed penalty w = 0 ∧ curvature w = 4*k*signed bias w := by
  have he : mom 0 (X (Y w) 1 0) = 0 := congrArg (fun A : Mat => A 1 0) (word_base w)
  have e := h.first
  have hs := h.second he
  rw [vec,map_add] at e
  simp only [he,mul_zero] at e
  change D (Y w) 1 0 + D (Y w) 2 0 = 0 at e
  have hp := word_projection w
  have hb := word_bias w
  have hu : D (Y w) 1 0 = 2*signed bias w := by omega
  change curvature w = 2*k*D (Y w) 1 0 at hs
  exact ⟨by omega,by rw [hs,hu]; ring⟩

theorem slope_test {w : Walk} (h : accepts (vec (Y w))) :
    signed penalty w = 0 ∧ ∃ k : ℤ, curvature w = 4*k*signed bias w ∧
      ((k = offset (vec (Y w)) ∧ onLine (align (vec (Y w)))) ∨
       |k - offset (vec (Y w))| ≤ width (X (Y w) 2 0) - width (X (Y w) 0 0)) := by
  by_cases hn : vec (Y w) = 0
  · have hh : onLine (vec (Y w)) := by rw [hn]; rfl
    obtain ⟨a,b⟩ := moments (local_line hh)
    exact ⟨a,0,b,.inl ⟨by rw [hn]; simp [offset],by rw [hn]; exact on_zero⟩⟩
  obtain ⟨k,e,s⟩ := ((accepts_iff _).mp h).bound hn
  obtain ⟨a,b⟩ := moments e
  refine ⟨a,k,b,?_⟩
  rcases s with s|⟨_,u⟩
  · exact .inl s.2
  · rw [excess_vec] at u
    exact .inr (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
