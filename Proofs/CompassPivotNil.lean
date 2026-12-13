import Proofs.CompassPivotUnipotent

/-! The image and kernel of G − I intersect trivially, so its powers all have the same kernel. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open MatrixAnisotropyBridge NormalizedReflectionFrame LaurentPolynomial
theorem unipotent {G : Mˣ} (hi : G ∈ isometries) {n : ℕ} (ht : (G.val - 1)^n = 0) :
    G = 1 := by
  apply Units.ext
  change G.val = 1
  induction n with
  | zero => rw [pow_zero] at ht; exact absurd ht one_ne_zero
  | succ n ih =>
    cases n with
    | zero => exact sub_eq_zero.mp (by simpa using ht)
    | succ n =>
      apply ih
      apply isotropic
      rw [pow_succ'] at ht
      have hh := fixed_orthogonal (G := G.val) hi ht
      calc
        _ = adj invert.toRingEquiv ((G.val-1) * (G.val-1)^n) * form * (G.val-1)^(n+1) := by
          rw [← pow_succ']
        _ = adj invert.toRingEquiv ((G.val-1)^n) *
            (adj invert.toRingEquiv (G.val-1) * form * (G.val-1)^(n+1)) := by
          rw [adj_mul,mul_assoc,mul_assoc,mul_assoc]
        _ = 0 := by rw [hh,mul_zero]



end
end Burau4.Compass.Pivot
