import Proofs.CompassBalanceExtremes

/-! Restrictions on every factorization of an exceptional entry. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate NormalizedReflectionFrame

theorem split_trivial {x : F2} (s : Gate.Split x) (t : X x=1) : x=1 := by
  obtain ⟨f,g,a,b,rfl⟩ := s
  have h : X f = X g⁻¹ := by
    calc
      X f = X (f*g*g⁻¹) := by rw [mul_inv_cancel_right]
      _ = X g⁻¹ := by rw [X_mul,t,one_mul]
  have hf := a.axis (by rw [h]; exact (vertex_of_mem (H.inv_mem b)).side.2)
  exact inj_H (H.mul_mem hf b) H.one_mem (folded_eq.mp (t.trans X_one.symm))

def Barriers (y : F2) :=
  (∀ u x v, Left u → x∈squares → v∈H → y≠u*x*v) ∧
  ∀ u v x k r l, Left u → v∈H → Itinerary 1 r x l → k≠0 →
    y=u*(generator 1 k*x)*v → Extremes l

theorem barriers {y : F2} (n : ¬Gate.Split y) (e : Gate.zero y) : Barriers y := by
  constructor
  · rintro u x v a b c rfl
    exact n ((exact_cosets a b c).mp e)
  rintro u v x k r l c b t h rfl
  exact t.extremes h c b e

def Narrow (w : Walk) := Gate.Candidate w ∧ Barriers (Y w)

theorem narrow {w : Walk} (h : Gate.Candidate w) (e : Gate.zero (Y w)) : Narrow w := by
  refine ⟨h,barriers (fun s => ?_) e⟩
  have t := h.1.core
  exact Bool.false_ne_true (t.reject.symm.trans ((fits_iff _).mpr ((ordered_iff t.reduced).mpr s)))

theorem faithful_iff_narrow :
    Function.Injective rho ↔ ∀ w, Narrow w → ¬Gate.zero (Y w) := by
  rw [faithful_iff_candidate]
  exact ⟨fun f w h => f w h.1,fun f w t e => f w (narrow t e) e⟩

theorem unfaithful_iff_narrow :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ w, Narrow w ∧ Gate.zero (Y w) := by
  rw [unfaithful_iff_candidate]
  constructor
  · rintro ⟨w,h,e⟩
    exact ⟨w,narrow h e,e⟩
  rintro ⟨w,h,e⟩
  exact ⟨w,h.1,e⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
