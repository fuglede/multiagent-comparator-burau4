import Proofs.CompassPoleModFour

/-! The phase on the six possible labels of a single generator. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def weight3 (i : ℤ) := if i%3=0 then (-1:ℤ) else if i%3=1 then 1 else 0
def shift (i k : ℤ) := rate i k + weight3 i*k

def a6 : Cusp.M := diagonal ![1-Cusp.s,Cusp.s,1]

theorem a6_eq : Z (axisGen^(1:ℤ)) 0 = a6 := by
  apply Matrix.ext; intro i j
  rw [Z_entry,axis_matrix]
  fin_cases i <;> fin_cases j <;> simp [mult_zero,a6,diagonalStep,at_neg,at_pos]

def residueTest (A : Cusp.M) (x : Eis) :=
  residues 4 (A 0 0 - x) ∧ residues 2 (A 1 0) ∧ residues 2 (A 2 0) ∧
  residues 2 (A 0 1) ∧ residues 2 (A 0 2)

theorem residue_phase {A : Cusp.M} {m : ℤ} (h : residueTest A (mult m)) : Phase A m := by
  simp only [residueTest,residues_iff,Int.cast_ofNat] at h
  exact ⟨h.1,⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩

theorem single_digit (i : ℤ) : Phase (Z (generator i 1) 0) (weight3 i) := by
  rw [generator,plain_mul,plain_mul,plain_periodic cross_period,
    plain_periodic cross_period i,a6_eq,← Int.toNat_of_nonneg (Int.emod_nonneg (-i) (by decide : (6:ℤ) ≠ 0)),
    ← Int.toNat_of_nonneg (Int.emod_nonneg i (by decide : (6:ℤ) ≠ 0)),zpow_natCast,zpow_natCast,
    plain_pow,plain_pow,b6_eq]
  apply residue_phase
  rw [mult_residue]
  have hw : weight3 i = weight3 (i%6) := by unfold weight3; split_ifs <;> omega
  rw [hw,show (-i)%6=(-(i%6))%6 by omega]
  rcases (by omega : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5) with h|h|h|h|h|h <;>
    rw [h] <;> unfold residueTest residues <;> decide +kernel

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
