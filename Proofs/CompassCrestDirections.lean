import Proofs.CompassCrestCarry

/-! Read a block in the orientation given by its crossing exponent. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

def view (j : ℤ) (x : F2) := if j<0 then (ofWord x).swap else ofWord x
def power (j k : ℤ) := if j<0 then -k else k
def flip (i j : ℤ) : Bool := decide ((i<0) ≠ (j<0))

theorem abs_power (j k : ℤ) : |power j k| = |k| := by
  unfold power; split <;> simp

theorem read (i j k : ℤ) (x : F2) :
    view j (crossGen^j*(axisGen^k*x)) =
      Col.run j.natAbs (pivot (flip i j) (power j k) (view i x)) := by
  by_cases e : j<0
  · have a : ∀ (y : F2), (ofWord (crossGen^j*y)).swap =
        Col.run j.natAbs (ofWord y).swap := by
      intro y
      conv_lhs => rw [show j= -(j.natAbs:ℤ) by omega]
      exact Col.backward _ _
    simp only [view,ite_eq_left e,a,flip_axis,power]
    by_cases h : i<0 <;> simp [h,e,flip,pivot,swap_twice]
  · have a : ∀ (y : F2), ofWord (crossGen^j*y) =
        Col.run j.natAbs (ofWord y) := by
      intro y
      conv_lhs => rw [show j= (j.natAbs:ℤ) by omega]
      exact Col.forward _ _
    simp only [view,ite_eq_right e,a,Col.axis,power]
    by_cases h : i<0 <;> simp [h,e,flip,pivot]

theorem initial_carry {i : ℤ} (hi : i≠0) (ho : i≠1) :
    Carry (view i (crossGen^i)) 0 := by
  obtain ⟨n,h,rfl|rfl⟩ := signs hi ho
  · rw [view,ite_eq_right (by omega : ¬(n:ℤ)+1<0),first_run]
    exact Carry.start h
  · rw [view,ite_eq_left (by omega : -(n:ℤ)<0),rev_run]
    exact Carry.start h

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
