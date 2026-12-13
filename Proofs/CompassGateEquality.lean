import Proofs.CompassGateEstimate

/-! A sharp width bound for the bottom-right entry, with equality characterized by the word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

/-- A nonempty product starting and ending on b. The indices are the first crossing exponent,
the group element, the width bound and the condition for attaining it. -/
inductive Spelling : ℤ → F2 → ℤ → Prop → Prop
  | start {i : ℤ} (hi : i≠0) : Spelling i (crossGen^i) (2*|i|) True
  | prepend {i j k h : ℤ} {x : F2} {P : Prop} (tail : Spelling i x h P)
      (hj : j≠0) (hk : k≠0) :
      Spelling j (crossGen^j*(axisGen^k*x)) (h+jumpCost j k) (P ∧ best i j k)

variable {i j k h : ℤ} {x : F2} {P : Prop}

theorem Spelling.bound (s : Spelling i x h P) :
    2*|i| ≤ h ∧ 2 ≤ h ∧
    ((P ∧ Span (look i x) h) ∨ (¬P ∧ Budget (look i x) (h-1))) := by
  induction s with
  | @start i hi =>
    refine ⟨le_rfl,by rw [abs_eq_max_neg]; omega,.inl ⟨True.intro,?_⟩⟩
    rw [last_start,← Int.natCast_natAbs]
    exact Span.start (by omega)
  | @prepend i j k h x P _ hj hk ih =>
    obtain ⟨_,hh,a⟩ := ih
    refine ⟨by unfold jumpCost; simp only [abs_eq_max_neg]; omega,
      by unfold jumpCost; simp only [abs_eq_max_neg]; omega,?_⟩
    rcases a with ⟨p,t⟩|⟨p,t⟩
    · by_cases b : best i j k
      · have d := b.2
        rw [abs_eq_max_neg] at d
        left
        refine ⟨⟨p,b⟩,?_⟩
        rw [jumpCost,b.2,show h+(2*|j|+2*1-1) = h+2*|j|+1 by omega]
        exact t.block b.1 hj (by omega)
      exact .inr ⟨fun z => b z.2,t.strict hj hk b⟩
    · right
      refine ⟨fun z => p z.1,?_⟩
      rw [show h+jumpCost j k-1=h-1+jumpCost j k by omega]
      exact t.block hj hk

def breadth (x : F2) := width (X x 2 2)

theorem Spelling.sharp (s : Spelling i x h P) :
    breadth x ≤ h ∧ (breadth x=h ↔ P) := by
  obtain ⟨_,hh,⟨p,t⟩|⟨p,t⟩⟩ := s.bound
  · have e := t.width_eq.2
    exact ⟨e.le,fun _ => p,fun _ => e⟩
  have e : breadth x ≤ h-1 := t.width_le (by omega)
  exact ⟨by omega,iff_of_false (by omega) p⟩

theorem breadth_cross (i : ℤ) : breadth (crossGen^i) = 2*|i| := by
  by_cases e : i=0
  · simp [e,breadth,X_one,width,peak_one.high_eq]
  exact (Spelling.start e).sharp.2.mpr True.intro

theorem breadth_axis (x : F2) (k l : ℤ) :
    breadth (axisGen^k*x*axisGen^l) = breadth x := by
  simp [breadth,X_mul,axis_matrix,diagonalStep]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
