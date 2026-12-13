import Proofs.CompassResolveLocate

/-! The two copies of the eigenform induction have opposite displacements. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

open Gate
variable {v w : Col} {q : Modulus} {p f a b i j h k l : ℤ} {d : Bool}
variable {n : ℕ}

theorem dual_initial (l : 4≤n) (d : q.val ∣ (n:ℤ)) :
    Full q (Col.run n origin.dual) := by
  have p : Mark (Col.plus origin.dual) (1+1) 1 := by
    simpa [Col.plus,origin,Col.dual,mul_comm (T 1 : R)] using long_mark.shift 1
  have r : Mark (Col.flat origin.dual) 1 1 := by
    simpa [Col.flat,origin,Col.dual,Modes.slope,mul_comm (T 1 : R)] using slope_mark.shift 1
  have m : Col.Cap (Col.minus origin.dual) (1+1) := by
    simp only [Col.minus,Col.dual,origin,map_zero,map_one,mul_zero,zero_add,mul_one]
    exact ((long_mark.cap.shift (-1)).mul (peak_T 1).cap).mono (by decide)
  refine ⟨_,_,_,_,create p r m (by decide) (by decide) l,by omega,
    .inr (.inr ⟨by rwa [show (n:ℤ)+(1+1)-1-1=n by omega],right_sep p r (by decide) n ?_⟩)⟩
  rw [Modes.difference]
  simp only [Col.dual,origin,map_zero,map_one,mul_zero,mul_one,zero_add,neg_zero]
  exact ⟨_,(((spread_mark.peak (by decide)).shift (-1)).mul (peak_T 1)).neg,by decide⟩

theorem dual_front {x : F2} (h : Modes.Path q i j k x) :
    Relay q (-power k (i-j)) (frontCol i k x).dual := by
  induction h with
  | @start q i k nz m =>
    rw [Balance.first_col,dual_run]
    exact (dual_initial (Modes.size nz m).1 (Modes.size nz m).2).relay _
  | @more q u i j r k l x _ s same t nz m ih =>
    rw [more_col i j k l,dual_run,dual_pivot]
    apply ih.advance (Modes.size nz m).1 (Modes.size nz m).2
    · rwa [abs_neg,abs_power]
    · rwa [abs_neg,abs_power]
    intro a b
    rw [abs_neg] at a b
    rw [turn_power _ _ _ _ _ t a b]
    split <;> rfl

theorem recognized {x : F2} (h : Modes.Path q i j k x) : Recognizable (frontCol i k x) := by
  have a := h.front
  have b := dual_front h
  refine ⟨⟨from_relay a,from_relay b⟩,a.bounds,b.bounds,?_⟩
  rcases a.1 with t|e
  · exact .inr (b.1.resolve_left (by omega)).reg
  exact .inl e.reg

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
