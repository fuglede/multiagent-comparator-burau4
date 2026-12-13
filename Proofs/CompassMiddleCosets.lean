import Proofs.CompassMiddleAlign

/-! At width four at most eight image double cosets occur, regardless of word length. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
variable {x y : F2} {c : Code}

theorem Tagged.read (a : Tagged x c) (b : Tagged y c) :
    ∃ j : ℤ, X x = X (y*axisGen^j) := by
  obtain ⟨k,s⟩ := a.align_col b
  have t : V (y⁻¹*x)=1 := by rw [V_mul,a.1,← b.1,← V_mul,inv_mul_cancel,V_one,b.1]
  have z (i : Fin 3) : X (y⁻¹*x) i 2 = T k*X (y⁻¹*y) i 2 := by
    rw [X_mul,X_mul,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [s,mul_left_comm]
  obtain ⟨j,e⟩ := axis_of_line t
    (by simpa [tailCol,X_one] using z 0)
    (by simpa [tailCol,X_one] using z 1)
  exact ⟨j,by rw [X_mul,← e,← X_mul,mul_inv_cancel_left]⟩

theorem HasCode.read (a : HasCode x c) (b : HasCode y c) :
    ∃ i j : ℤ, X x=X (crossGen^i*y*axisGen^j) := by
  obtain ⟨m,u⟩ := a
  obtain ⟨n,v⟩ := b
  obtain ⟨j,h⟩ := u.read v
  refine ⟨-m+n,j,?_⟩
  rw [zpow_add,mul_assoc (crossGen^(-m)),mul_assoc (crossGen^(-m)),X_mul,← h,
    ← X_mul,← mul_assoc,← zpow_add,neg_add_cancel,zpow_zero,one_mul]

theorem HasCode.same (a : HasCode x c) (b : HasCode y c) :
    observable x=observable y := by
  obtain ⟨i,j,e⟩ := a.read b
  have t : observable x=observable (crossGen^i*y*axisGen^j) := by
    simp only [observable,tailCol,e]
  rw [t,observable_right,observable_left]

theorem eight : ∃ reps : Code → F2, ∀ x : F2, width (observable x)=4 →
    ∃ (c : Code) (i j : ℤ),
      rho (foldFree x) = rho (foldFree (crossGen^i*reps c*axisGen^j)) := by
  classical
  have pick (c : Code) : ∃ y : F2, (∃ x, HasCode x c) → HasCode y c := by
    by_cases h : ∃ x, HasCode x c
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨1,fun t => (h t).elim⟩
  choose reps h using pick
  refine ⟨reps,?_⟩
  intro x w
  obtain ⟨c,a⟩ := encode w
  obtain ⟨i,j,r⟩ := a.read (h c ⟨x,a⟩)
  exact ⟨c,i,j,rho_eq.mp r⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
