import Proofs.CompassPoleAllThree

/-! The trimmed word has at least four letters, with no bound on their levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem sign_nonzero (d : Bool) : sign d ≠ 0 := by cases d <;> decide
theorem sign_size (d e : Bool) : Signed (sign d) (sign e) := by cases d <;> cases e <;> unfold Signed <;> decide

theorem no_pair {w : Walk} (h : Outer w) (a : accepts (vec (Y w)))
    (i j k l : ℤ) (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0) :
    Y w ≠ generator i k*generator j l := by
  intro e
  have t := a
  rw [e] at t
  obtain ⟨_,rfl⟩ := pair_only hi ho hk t
  exact (remaining h a).unpaired i j k hi ho hk e

theorem length_four {w : Walk} (h : Outer w) (a : accepts (vec (Y w))) : 4 ≤ w.length := by
  have hy : Y []=1 := map_one exchange
  rcases w with _|⟨⟨i,d⟩,w⟩
  · exact (h.off rfl).elim
  obtain ⟨hi,ho⟩ := h.first _ _ _ rfl
  rcases w with _|⟨⟨j,e⟩,w⟩
  · rw [Y_cons,hy,mul_one] at a
    exact (mul_ne_zero (sign_nonzero d) (ne_of_gt (costs hi ho).pos)
      (((correct_gen i (sign d)).test a).1)).elim
  rcases w with _|⟨⟨r,f⟩,w⟩
  · apply False.elim
    apply no_pair h a i j (sign d) (sign e) hi ho (sign_nonzero d)
    rw [Y_cons,Y_cons,hy,mul_one]
  rcases w with _|⟨s,w⟩
  · obtain ⟨hr,hp⟩ := h.last r f [(i,d),(j,e)] rfl
    simp only [Y_cons,hy,mul_one] at a
    exact (all_three hi ho hr hp (sign_nonzero d) (sign_size d e) (sign_size d f) a).elim
  · simp

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
