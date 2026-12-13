import Proofs.CompassSevenOpposite

/-! Separate the two-double case from the other candidates for a kernel braid. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Heights Pivot

def Separate :=
  ∀ i j k l : ℤ, ∀ p q : List ℤ, i ≠ k → j ≠ l → p.length = q.length → 6 ≤ p.length →
    matrixPath (Seven.join i j k l p q) ≠ 1

theorem free_iff_separate : Function.Injective positive ↔ Separate := by
  classical
  rw [free_iff_strings]
  constructor
  · intro h i j k l p q hi _ _ _ he
    exact hi (List.cons.inj (h ((join_iff _ _ _ _ _ _).mp he))).1
  · intro h
    by_contra hf
    have hex : ∃ n, ∃ p q, p ≠ q ∧ pathM p = pathM q ∧ p.length = n := by
      unfold Function.Injective at hf
      push Not at hf
      obtain ⟨p,q,hp,hn⟩ := hf
      exact ⟨_,p,q,hn,hp,rfl⟩
    obtain ⟨p,q,hne,he,hl⟩ := Nat.find_spec hex
    obtain ⟨i,j,k,l,u,v,rfl,rfl,hi,hj⟩ := minimal_split hne he
      (fun p q hn hh => hl.symm ▸ Nat.find_min' hex ⟨p,q,hn,hh,rfl⟩)
    have hc := (join_iff _ _ _ _ _ _).mpr he
    have hb := join_bound hi hc
    exact h i j k l u v hi hj hb.1 hb.2 hc

theorem braid_of_join {i j k l : ℤ} {p q : List ℤ} (hi : i ≠ k) (hj : j ≠ l)
    (he : matrixPath (Seven.join i j k l p q) = 1) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 :=
  unfaithful_of_path _ (reduced_join hi hj p q) (by simp [Seven.join]) he

theorem single_limit {u v : List Bool} (h : IdentityCycle (Heights.expand (excursion u v))) :
    8 ≤ u.count true ∧ 8 ≤ v.count false ∧ 14 ≤ u.length ∧
    31 ≤ (Heights.expand (excursion u v)).count false := by
  have he := (excursion_iff _ _).mp h
  have hn : (true :: v ++ [true]) ≠ (false :: u.reverse ++ [false]) := by simp
  have ha := minority he.symm (Ne.symm hn) true
  have hb := minority he hn false
  simp at ha hb
  obtain ⟨_,_,_,_,_,hl⟩ := excursion_counts h
  have := Compass.counts u
  have := (excursion_counts h).2.1
  rw [length_excursion]
  omega

theorem faithful_iff_separate :
    Function.Injective rho ↔ Separate ∧
      ∀ m s, Heights.Candidate m s → 2 ≤ (spine s).count false →
        Matrix.trace (pencil (Heights.expand s)) ≠ 3*Polynomial.X^((Heights.expand s).count false) := by
  rw [faithful_iff_tests,← free_iff_test,free_iff_separate]

end
end Burau4.Compass.Seven
