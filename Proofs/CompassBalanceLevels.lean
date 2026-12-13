import Proofs.CompassBalanceSequence

/-! Detection on arbitrary level paths with a common absolute step. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open NormalizedReflectionFrame

inductive Traverses (m : ℤ) : ℤ → ℤ → F2 → Prop
  | start (i : ℤ) {k : ℤ} (hk : k≠0) : Traverses m i k (generator i k)
  | more {i j k l : ℤ} {x : F2} (tail : Traverses m j l x)
      (step : |i-j|=m) (nz : k≠0) (total : 4 ≤ |k|+|l|) :
      Traverses m i k (generator i k*x)

variable {m i j k l : ℤ} {x : F2}

theorem Traverses.front (h : Traverses m i k x) (t : 3≤m) :
    Passes m k (exchange (crossGen^i*x)) := by
  induction h with
  | start i h =>
    rw [generator,← mul_assoc,← mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,one_mul,
      map_mul,map_zpow,map_zpow,exchange_a,exchange_b]
    exact Passes.begin h _ _
  | @more i j k l x _ s n a ih =>
    have e : crossGen^i*(generator i k*x) = axisGen^k * (crossGen^(i-j)*(crossGen^j*x)) := by
      simp only [generator,sub_eq_add_neg,zpow_add,zpow_neg]
      group
    rw [e,map_mul,map_mul,map_zpow,map_zpow,exchange_a,exchange_b]
    exact ih.prepend t s n a

theorem Traverses.detect (h : Traverses m i k x) (t : 3≤m) :
    rho (foldFree x) ≠ 1 := by
  intro e
  have a : rho (foldFree (exchange x)) = 1 :=
    (Nielsen.reword_ker [.swapBasis] _).mpr e
  apply (h.front t).distinct i
  rw [map_mul,map_zpow,exchange_b,map_mul,map_mul,a,mul_one]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
