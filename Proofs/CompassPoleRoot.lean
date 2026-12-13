import Proofs.CompassPoleShort

/-! Nonvanishing of the top entry at any specialization with z + z⁻¹ = 1. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem norm_factor {p : Coord} (h : Reach p) : 1+Sides.S ∣ 1-balance p := by
  induction h with
  | @start q h =>
    have e : q.1 = -q.2 := eq_neg_of_add_eq_zero_left h
    refine ⟨sq q.2,?_⟩
    simp only [balance,e,sq,map_neg]; ring
  | move i _ ih => rwa [balance_turn]
  | flip _ ih => rwa [balance_mirror]

theorem root_test {K : Type} [CommRing K] [Nontrivial K] (f : R →+* K)
    (hf : f (1+Sides.S) = 0) {x : F2} (h : accepts (vec x)) : f (X x 0 0) ≠ 0 := by
  obtain ⟨g,e⟩ := norm_factor ((accepts_iff _).mp h)
  rw [balance_vec,sq] at e
  intro hz
  have he := congrArg f e
  simp only [map_sub,map_mul,map_one,hz,zero_mul,sub_zero,hf] at he
  exact one_ne_zero he

abbrev K7 := ZMod 7
def root : K7ˣ := ⟨3,5,by decide,by decide⟩
def atRoot (u : K7ˣ) : R →+* K7 := eval₂ (Int.castRingHom _) u
def Sixth (u : K7ˣ) := (u : K7) + (↑u⁻¹ : K7) = 1

theorem at_sixth {u : K7ˣ} (hu : Sixth u) {x : F2} (h : accepts (vec x)) :
    atRoot u (X x 0 0) ≠ 0 := by
  let : Nontrivial K7 := ⟨0,1,by decide⟩
  apply root_test (atRoot u) _ h
  simp only [atRoot,Sides.S,map_add,map_one,map_neg,eval₂_T,zpow_one,zpow_neg_one]
  unfold Sixth at hu
  linear_combination -hu

abbrev Vector7 := K7 × K7 × K7

def column7 (u : K7ˣ) (x : F2) : Vector7 :=
  (atRoot u (X x 0 0),atRoot u (X x 1 0),atRoot u (X x 2 0))

def diag7 (u : K7ˣ) (k : ℤ) (p : Vector7) : Vector7 :=
  (↑(u^(-k))*p.1,↑(u^k)*p.2.1,p.2.2)

def next7 (u : K7ˣ) (p : Vector7) : Vector7 :=
  (-2*p.2.1-(1+(↑u⁻¹ : K7))*p.2.2,p.1,(1+(u : K7))*p.2.1 + 2*p.2.2)

def swap7 (p : Vector7) : Vector7 := (p.2.1,p.1,p.2.2)

theorem diag7_col (u : K7ˣ) (k : ℤ) (x : F2) :
    column7 u (axisGen^k*x) = diag7 u k (column7 u x) := by
  simp [column7,X_mul,axis_matrix,diagonalStep,diag7,atRoot,eval₂_T]; exact ⟨mul_comm _ _,mul_comm _ _⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
