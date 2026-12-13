import Proofs.CompassModesControl

/-! Read the second coordinate, including the tie with opposite signs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {v : Col} {f g p h k i j a b : ℤ}

theorem Frame.y_low (e : Frame v p f a b) (l : p-f≤1) : Mark v.y f b := by
  apply mark_cancel
  rw [y_formula,sub_eq_add_neg,sub_eq_add_neg]
  exact smaller (smaller e.vf (e.up.cap.shift (-2)).neg (by omega)) e.low.neg (by omega)

theorem Frame.y_tie (e : Frame v p f a b) (l : p-f=2) : Mark v.y f (b-a) := by
  apply mark_cancel
  rw [y_formula,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg]
  have z := e.up.shift (-2)
  rw [show -2+p=f by omega] at z
  exact smaller (e.vf.add (negate z)) e.low.neg (by omega)

theorem Frame.y_high (e : Frame v p f a b) (l : 3≤p-f) : Mark v.y (p-2) (-a) := by
  apply mark_cancel
  rw [y_formula,sub_eq_add_neg,sub_eq_add_neg,add_comm (spread*_)]
  have z := e.up.shift (-2)
  rw [show -2+p=p-2 by omega] at z
  exact smaller (smaller (negate z) e.vf.cap (by omega)) e.low.neg (by omega)

theorem Frame.y_small (e : Frame v p f a b) (u : Legal v p f a b) (l : p-f≤2) :
    ∃ c, Mark v.y f c ∧ 0 < b*c := by
  by_cases t : p-f=2
  · have s : a*b < 0 := by unfold Legal at u; omega
    refine ⟨_,e.y_tie t,?_⟩
    nlinarith [sq_nonneg b]
  exact ⟨_,e.y_low (by omega),mul_self_pos.mpr e.eb⟩

theorem Frame.x_small (e : Frame v p f a b) (u : Legal v p f a b) (l : p-f≤2) :
    ∃ i, Col.Peak v.x i ∧ f-2≤ i ∧ i≤f+1 := by
  have t := (e.low.shift (-1)).neg
  rcases lt_trichotomy (p-f) 1 with q|q|q
  · refine ⟨f,?_,by omega,by omega⟩
    apply peak_cancel denom_peak (i:=f) _ (by omega)
    rw [x_formula,sub_eq_add_neg,sub_eq_add_neg]
    exact ((e.vf.peak e.eb).add (e.up.cap.shift (-1)).neg (by omega)).add t (by omega)
  · have s : Sep v p f := by rcases u with h|h|h <;> first | exact h.2 | omega
    have z := s.2.neg
    rw [show f-p= -1 by omega,neg_sub] at z
    have m := (z.err (y:=denom*v.x) (by rw [x_formula,sub_sub_cancel_left]; exact t)
      (by omega)).cancel denom_peak (j:=f-2) (by omega)
    obtain ⟨i,r,h⟩ := m
    refine ⟨i,r,h,?_⟩
    have bnd : Col.Cap (denom*v.x) f := by
      rw [x_formula,sub_eq_add_neg,sub_eq_add_neg]
      exact (e.vf.cap.add (e.up.cap.shift (-1)).neg le_rfl (by omega)).add t le_rfl (by omega)
    have := (denom_peak.mul r).le bnd
    omega
  refine ⟨-1+p,?_,by omega,by omega⟩
  apply peak_cancel denom_peak (i:= -1+p) _ (by omega)
  rw [x_formula,sub_eq_add_neg,sub_eq_add_neg]
  exact (((e.up.peak e.ua).shift (-1)).neg.after e.vf.cap (by omega)).add t (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
