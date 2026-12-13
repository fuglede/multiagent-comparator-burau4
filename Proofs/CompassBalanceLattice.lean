import Proofs.CompassBalanceIslands

/-! On one residue class of levels only pairs of adjacent short powers need be excluded. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate NormalizedReflectionFrame

inductive Lattice : ℤ → ℤ → F2 → Prop
  | start (i : ℤ) {k : ℤ} (hk : k≠0) : Lattice i k (generator i k)
  | more {i j k l : ℤ} {x : F2} (tail : Lattice j l x)
      (step : 3 ∣ i-j) (ne : i≠j) (nz : k≠0) (large : 3≤|k| ∨ 3≤|l|) :
      Lattice i k (generator i k*x)

variable {i j k l : ℤ} {x : F2}

theorem Lattice.front (h : Lattice i k x) :
    Island k.natAbs (look k (exchange (crossGen^i*x))) := by
  induction h with
  | @start i k h =>
    rw [generator,← mul_assoc,← mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,one_mul,
      map_mul,map_zpow,map_zpow,exchange_a,exchange_b,last_read]
    have e : look k (axisGen^i) = origin := by
      unfold look
      split <;> simp [tailCol,axis_matrix,diagonalStep,origin,Col.swap]
    rw [e]
    exact start_island (by omega)
  | @more i j k l x _ s n a b ih =>
    have e : crossGen^i*(generator i k*x) = axisGen^k * (crossGen^(i-j)*(crossGen^j*x)) := by
      simp only [generator,sub_eq_add_neg,zpow_add,zpow_neg]
      group
    rw [e,map_mul,map_mul,map_zpow,map_zpow,exchange_a,exchange_b,read_last l]
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at b
    refine ih.advance ?_ ?_ _ (by omega) (by omega)
    · rw [abs_power,abs_eq_max_neg]; omega
    unfold power; split <;> omega

theorem Lattice.detect (h : Lattice i k x) : rho (foldFree x) ≠ 1 := by
  intro e
  have a : rho (foldFree (exchange x)) = 1 :=
    (Nielsen.reword_ker [.swapBasis] _).mpr e
  have b : X (exchange (crossGen^i*x)) = X (axisGen^i) := by
    apply rho_eq.mpr
    rw [map_mul,map_zpow,exchange_b,map_mul,map_mul,a,mul_one]
  have z := h.front.ne
  unfold look at z
  split at z <;> simp [tailCol,b,axis_matrix,diagonalStep,Col.swap,-map_mul,-map_zpow] at z

theorem Lattice.add_power (h : Lattice i k x) (t : |k| ≤ |l+k|) (n : l+k≠0) :
    Lattice i (l+k) (generator i l*x) := by
  have e : generator i l*generator i k=generator i (l+k) := by
    simp only [generator,zpow_add,zpow_neg]
    group
  cases h with
  | start i _ => rw [e]; exact .start _ n
  | more a b c d f => rw [← mul_assoc,e]; exact a.more b c n (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
