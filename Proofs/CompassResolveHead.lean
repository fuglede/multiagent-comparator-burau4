import Proofs.CompassResolveEnds

/-! An arbitrary nonzero power, even a unit, can be compared with the start of a path. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

open Gate
variable {q t : Modulus} {i j r k l m : ℤ} {x y : F2}

theorem origin_minus : Col.Peak (Col.minus origin) 0 := by
  simp only [Col.minus,origin,mul_zero,zero_add,mul_one]
  exact (long_mark.peak (by decide)).shift (-1)

theorem origin_flat : Col.Peak (Col.flat origin) 0 := by
  simp only [Col.flat,origin,zero_add,mul_one]
  exact slope_mark.peak (by decide)

theorem distinct (e : Quiet (frontCol i k x)) : output x ≠ output 1 := by
  intro t
  have z : frontCol i k x=origin := by
    rw [col_change i i k k t]
    simp [Crest.flip,power,pivot,frontCol,look,tailCol,axis_matrix,diagonalStep,origin,
      Col.swap,Col.change,exchange_b]
  rw [z] at e
  exact e.excludes origin_flat.cap origin_minus

theorem single (i : ℤ) (nz : k≠0) : BothQuiet (frontCol i k (generator i k)) := by
  rw [Balance.first_col,BothQuiet,dual_run]
  have u : Col.Peak (Col.flat origin.dual) 1 := by
    simpa [Col.flat,Col.dual,origin] using origin_flat.mul (peak_T 1)
  have w : Col.Peak (Col.minus origin.dual) 1 := by
    simpa [Col.minus,Col.dual,origin] using origin_minus.mul (peak_T 1)
  exact ⟨after_power origin_flat origin_minus.cap (by omega), after_power u w.cap (by omega)⟩

def Tail (i : ℤ) (x : F2) :=
  x=1 ∨ ∃ j k, Recognizable (frontCol j k x) ∧ 2≤|i-j|

theorem Tail.quiet (a : Tail i x) (nz : k≠0) :
    BothQuiet (frontCol i k (generator i k*x)) := by
  rcases a with rfl|⟨j,l,h,s⟩
  · rw [mul_one]; exact single i nz
  obtain ⟨_,⟨_,_,u⟩,⟨_,_,v⟩,_⟩ := h
  rw [more_col i j k l,BothQuiet,dual_run,dual_pivot]
  exact ⟨after_jump u (by rwa [abs_power]) _ (by omega),
    after_jump v (by rwa [abs_neg,abs_power]) _ (by omega)⟩

theorem identify (a : Recognizable (frontCol j l y)) (b : BothQuiet (frontCol i k x))
    (e : output x=output y) : i=j ∧ (k<0 ↔ l<0) := by
  rw [col_change i j k l e] at b
  obtain ⟨u,v⟩ := a.locate b
  unfold power at v
  unfold Crest.flip at u
  simp at u
  split at v <;> exact ⟨by omega,by tauto⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
