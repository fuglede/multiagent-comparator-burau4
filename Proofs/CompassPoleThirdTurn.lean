import Proofs.CompassPoleOddPlane

/-! Transport between the two inner external classes at exponents two and four. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def model (j l : ℤ) : Cusp.M :=
  (↑(ζ^(rate j l%6)) : Eis) • (b6^((-j)%6).toNat *
    diagonal ![Cusp.conj ↑(ζ^l),↑(ζ^l),1] * b6^j.toNat)

theorem model_eq (i k : ℤ) : Z (generator i k) (rate i k) = model (i%6) (k%6) := by
  have ha : Z (axisGen^k) 0 = diagonal ![Cusp.conj ↑(ζ^(k%6)),↑(ζ^(k%6)),1] := by
    have e : atSix (T k) = (↑(ζ^(k%6)):Eis) := mult_residue k
    have f : atSix (T (-k)) = Cusp.conj ↑(ζ^(k%6)) := by rw [← invert_T,at_bar,e]
    apply Matrix.ext; intro a b
    rw [Z_entry,axis_matrix]
    fin_cases a <;> fin_cases b <;> simp [mult_zero,diagonalStep,e,f]
  have hr : rate i k%6=rate (i%6) (k%6)%6 := by
    rw [rate,rate,show i%6%2=i%2 by omega]
    rcases (crossing i).tag with e|e <;> rw [e] <;> omega
  have hz (x : F2) : Z x (rate i k) = mult (rate i k) • Z x 0 := by
    rw [Z,Z,mult_zero,one_smul]
  rw [hz,mult_residue,hr,generator,plain_mul,plain_mul,plain_periodic cross_period,
    plain_periodic cross_period i,ha,← Int.toNat_of_nonneg (Int.emod_nonneg (-i) (by decide : (6:ℤ) ≠ 0)),
    ← Int.toNat_of_nonneg (Int.emod_nonneg i (by decide : (6:ℤ) ≠ 0)),zpow_natCast,zpow_natCast,
    plain_pow,plain_pow,b6_eq,show (-i)%6=(-(i%6))%6 by omega]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg i (by decide : (6:ℤ) ≠ 0))]
  rfl

theorem third_mark {i j k l : ℤ} (hi : i%6=3 ∨ i%6=4) (hj : i%6+j%6=7)
    (hk : k%6=2 ∨ k%6=4) (hl : k%6=l%6) :
    twisted (Z (generator i (-k)) (rate i (-k))) (Z (generator j l) (rate j l)) := by
  rw [model_eq,model_eq,← hl,show (-k)%6=6-k%6 by omega,show j%6=7-i%6 by omega]
  rcases hi with a|a <;> rcases hk with b|b <;> rw [a,b] <;> unfold twisted <;> decide +kernel

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
