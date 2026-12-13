import Proofs.CompassPolePlaneParity

/-! The first column of the half-turn in the four external residue classes. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def half (i : ℤ) := (-1:Eis) •
  (b6^((-i)%6).toNat * diagonal ![(-1:Eis),-1,1] * b6^(i%6).toNat)

theorem half_eq {k : ℤ} (h : k%6=3) (i : ℤ) :
    Z (generator i k) (rate i k) = half i := by
  have ha : Z (axisGen^k) 0 = diagonal ![(-1:Eis),-1,1] := by
    have e : atSix (T k) = -1 := by change mult k = _; rw [mult_residue,h]; decide
    have f : atSix (T (-k)) = -1 := by rw [← invert_T,at_bar,e,map_neg,map_one]
    apply Matrix.ext; intro a b
    rw [Z_entry,axis_matrix]
    fin_cases a <;> fin_cases b <;> simp [mult_zero,diagonalStep,e,f]
  have hb : mult (rate i k) = -1 := by
    have hh : rate i k%6=3 := by
      rcases (crossing i).tag with e|e <;> rw [rate,e] <;> omega
    rw [mult_residue,hh]; decide
  have hz (x : F2) : Z x (rate i k) = (-1:Eis) • (Z x 0) := by
    rw [Z,hb,Z,mult_zero,one_smul]
  rw [hz,generator,plain_mul,plain_mul,plain_periodic cross_period,
    plain_periodic cross_period i,ha,← Int.toNat_of_nonneg (Int.emod_nonneg (-i) (by decide : (6:ℤ) ≠ 0)),
    ← Int.toNat_of_nonneg (Int.emod_nonneg i (by decide : (6:ℤ) ≠ 0)),zpow_natCast,zpow_natCast,
    plain_pow,plain_pow,b6_eq]; rfl

def mark (A B : Cusp.M) :=
  A 0 0 = B 0 0 ∧ residues 4 (B 1 0) ∧ residues 4 (B 2 0) ∧
   ((¬residues 8 (A 1 0)) ∧ residues 8 (B 1 0) ∨
    (¬residues 8 (A 2 0)) ∧ residues 8 (B 2 0))

theorem half_mark {i k : ℤ} (hi : 2 ≤ i%6) (h : k%6=3) :
    mark (Z (generator i k) (rate i k)) (Z (generator (1-i) k) (rate (1-i) k)) := by
  rw [half_eq h,half_eq h]
  unfold half
  rw [show (-i)%6=(-(i%6))%6 by omega,show (1-i)%6=(1-i%6)%6 by omega,
    show (-(1-i))%6=(-(1-i%6))%6 by omega]
  rcases (by omega : i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5) with e|e|e|e <;>
    rw [e] <;> unfold mark residues <;> decide +kernel

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
