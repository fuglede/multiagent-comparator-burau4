import Proofs.CompassMiddleIdentity

/-! The sampled correlation sum detects precisely the reference double coset in the image. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {v : Col} {x : F2}

/-- Sum the correlations at distances congruent to three modulo four, with both signs. -/
def score (x : F2) := sample (sq (observable x))

theorem score_left (i : ℤ) (x : F2) : score (crossGen^i*x)=score x := by
  rw [score,observable_left]; rfl

theorem score_zero (h : represents x) : score x=0 := by
  have t : sq Modes.slope=1+1+Resolve.weight := by
    simp only [sq,Modes.slope,Resolve.weight,map_add,map_one,invert_T,neg_neg]
    linear_combination Col.unit_T
  rw [score,exact_value h,t,map_add,map_add,sample_one,Resolve.weight,map_add,sample_T,sample_T]
  decide

theorem sample_width (h : Based v) (e : 0 ≤ sample (sq (Col.flat v))) :
    width (Col.flat v)=1 := by
  obtain ⟨p,f,m,a,b,c,hp,hf,hm⟩ := factors h
  rw [identity h.orbit a b c hf] at e
  have := card_pos hp
  have := card_pos hm
  have := card_bound p
  have := card_bound m
  obtain ⟨i,rfl⟩ := single hp (by omega)
  obtain ⟨j,rfl⟩ := single hm (by omega)
  have t (k : ℤ) : sq (T k)=1 := by rw [sq,invert_T,← T_add,add_neg_cancel,T_zero]
  have w := reduce_norm h.orbit a c
  rw [t,t,add_sub_cancel_right,mul_one] at w
  have z : Col.Peak (1+1+Resolve.weight) 1 := by
    rw [add_comm (1+1 : R)]
    exact Resolve.weight_peak.add (peak_one.cap.add peak_one.cap le_rfl le_rfl) (by decide)
  rw [← high_sq,w,z.high_eq]

theorem score_nonneg_iff : 0 ≤ score x ↔ represents x := by
  constructor
  · intro e
    obtain ⟨i,h⟩ := centre x
    rw [← score_left (-i)] at e
    have t : width (observable (crossGen^(-i)*x))=1 := sample_width (based h) e
    rw [observable_left] at t
    exact represents_of_narrow t.le
  exact fun h => (score_zero h).ge

theorem score_nonpos (x : F2) : score x ≤ 0 := by
  by_contra! h
  exact h.ne (score_zero (score_nonneg_iff.mp h.le)).symm

theorem faithful_iff_score :
    Faithful ↔ ∀ x : F2, ¬simple x → score x < 0 := by
  rw [faithful_iff_recognize]
  constructor
  · exact fun h x n => lt_of_not_ge (fun e => n (h x (score_nonneg_iff.mp e)))
  intro h x t
  by_contra n
  exact (h x n).ne (score_zero t)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
