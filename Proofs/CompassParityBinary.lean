import Proofs.CompassParityFamilies

/-! Independent gap parities and four obstructions for the positive binary monoid. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

variable {v w : List Bool} {t : ℤ}

def Gaps (v : List Bool) := ∃ t : ℤ, (profile v).IsChain fun i j => 2 ∣ i-j-t

theorem of_stairs {p : List ℤ} (a : (stairs p).IsChain (fun i j => 2 ∣ i-j-t)) :
    p.IsChain (fun i j => 2 ∣ j-i-t) := by
  induction p with
  | nil => exact List.isChain_nil
  | cons i p ih =>
    cases p with
    | nil => exact List.isChain_singleton _
    | cons j p =>
      rw [stairs,stairs,List.isChain_cons_cons] at a
      refine List.IsChain.cons_cons ?_ (ih a.2)
      simp only [List.sum_cons] at a
      omega

theorem Gaps.unblocked (e : Gaps v) : Unblocked (indices 0 v) := by
  obtain ⟨t,a⟩ := e
  apply (same_parity (t:=t) _).unblocked
  apply of_stairs
  rw [stairs_indices,List.isChain_map]
  exact a.imp (by intro i j h; omega)

theorem Gaps.unique (a : Gaps v) (b : Gaps w)
    (e : Heights.positive v=Heights.positive w) : v=w :=
  positive_unique a.unblocked b.unblocked e

def blocked (v w : List Bool) :=
  ¬Unblocked (indices 0 v) ∨ ¬Unblocked (indices 0 w)

theorem obstruction (e : Heights.positive v=Heights.positive w) (n : v≠w) :
    blocked v w ∧ blocked v.reverse w.reverse := by
  have g : Heights.positive v.reverse=Heights.positive w.reverse := by
    simpa [product] using product_eq e
  constructor
  · exact or_iff_not_imp_left.mpr fun h b => n (positive_unique (not_not.mp h) b e)
  exact or_iff_not_imp_left.mpr fun h b =>
    n (List.reverse_inj.mp (positive_unique (not_not.mp h) b g))

theorem four_tests (e : Heights.positive v=Heights.positive w) (n : v≠w) :
    (blocked v w ∧ blocked v.reverse w.reverse) ∧
    (blocked (Compass.flip v) (Compass.flip w) ∧
      blocked (Compass.flip v).reverse (Compass.flip w).reverse) := by
  refine ⟨obstruction e n,obstruction (flip_positive e) (fun h => n ?_)⟩
  simpa [Compass.flip,Function.comp_def] using congrArg Compass.flip h

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
