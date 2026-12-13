import Proofs.CompassMiddleLine

/-! Faithfulness reduces to a lower bound for the width of one scalar off a double coset. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
variable {x : F2}

def simple (x : F2) := ∃ i j : ℤ, x=crossGen^i*axisGen^j
def represents (x : F2) := ∃ i j : ℤ, X x = X (crossGen^i*axisGen^j)

theorem represents_of_narrow (w : width (observable x) ≤ 1) : represents x := by
  obtain ⟨i,e⟩ := centre x
  obtain ⟨j,h⟩ := narrow_axis e (by rw [observable_left]; exact w)
  refine ⟨i,j,?_⟩
  rw [X_mul,← h,← X_mul,← mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,one_mul]

theorem exact_value (h : represents x) : observable x=Modes.slope := by
  obtain ⟨i,j,t⟩ := h
  have p : observable x=observable (crossGen^i*axisGen^j) := by
    simp only [observable,tailCol,t]
  rw [p,observable_left,← one_mul (axisGen^j),observable_right,observable,tail_one]
  simp [Col.flat,origin,Modes.slope]

theorem width_one (h : represents x) : width (observable x)=1 := by
  rw [exact_value h,(measure slope_ends).2.1]; rfl

theorem narrow_iff : width (observable x) ≤ 1 ↔ represents x :=
  ⟨represents_of_narrow,fun h => (width_one h).le⟩

theorem simple_kernel (h : simple x) (t : X x=1) : x=1 := by
  obtain ⟨i,j,rfl⟩ := h
  have u : V (crossGen^i*axisGen^j)=1 := by rw [V,t,value_one]
  rw [V_mul,axis_value,mul_one] at u
  change powerB i=1 at u
  have v := (first_col i).1
  rw [u,Matrix.one_apply_eq] at v
  have z : i=0 := by nlinarith
  rw [z,zpow_zero,one_mul,axis_matrix] at t
  have p := congrArg (fun A : M => A 1 1) t
  have jz : j=0 := T_inj (by simpa [diagonalStep] using p)
  simp [z,jz]

theorem faithful_iff_recognize : Faithful ↔ ∀ x : F2, represents x → simple x := by
  rw [faithful_iff_free]
  constructor
  · rintro h x ⟨i,j,t⟩
    exact ⟨i,j,h (rho_eq.mp t)⟩
  intro h
  apply (injective_iff_map_eq_one _).mpr
  intro x t
  have e : X x=1 := by
    rw [← X_one,rho_eq,map_one,map_one]
    exact t
  exact simple_kernel (h x ⟨0,0,by simp [e,X_one]⟩) e

theorem faithful_iff_width :
    Faithful ↔ ∀ x : F2, ¬simple x → 2 ≤ width (observable x) := by
  rw [faithful_iff_recognize]
  constructor
  · intro h x n
    by_contra! t
    exact n (h x (represents_of_narrow (by omega)))
  intro h x t
  by_contra n
  have := h x n
  rw [width_one t] at this
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
