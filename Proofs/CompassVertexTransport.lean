import Proofs.CompassVertexDiagonal

/-! Move equations between the Laurent, folded and braid frames. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

theorem folded_eq {x y : F2} : X x = X y ↔ folded x = folded y := by
  constructor
  · intro h
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul]
    apply trace_test
    rw [X_mul,h,← X_mul,mul_inv_cancel,X_one,Matrix.trace_fin_three]
    simp
    norm_num
  · intro h
    rw [X,X,h]

theorem rho_eq {x y : F2} : X x = X y ↔ rho (foldFree x) = rho (foldFree y) := by
  rw [folded_eq,← mul_inv_eq_one,← mul_inv_eq_one (a := rho (foldFree x)),
    ← map_inv,← map_mul,← map_inv,← map_mul,← map_inv,← map_mul,rho_eq_one_iff]

theorem transport {f g x : F2} :
    X f * X x = X x * X g ↔ rho (foldFree f) * rho (foldFree x) =
    rho (foldFree x) * rho (foldFree g) := by
  rw [← X_mul,← X_mul,rho_eq,map_mul,map_mul,map_mul,map_mul]

theorem remove_power {f g x : F2} {k : ℤ} (hk : k ≠ 0)
    (h : X (f^k) * X x = X x * X (g^k)) : X f * X x = X x * X g := by
  rw [transport,map_zpow,map_zpow,map_zpow,map_zpow,← eq_mul_inv_iff_mul_eq,
    mul_assoc] at h
  rw [transport]
  have e : rho (foldFree f)^k = rho (foldFree (x*g*x⁻¹))^k := by
    rw [h,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,conj_zpow,mul_assoc]
  have hu : rho (foldFree f) = rho (foldFree (x*g*x⁻¹)) := by
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast,zpow_natCast,zpow_natCast] at e
      rw [Int.ofNat_eq_natCast] at hk
      exact FoldRigidity.unique_root (by omega) e
    | negSucc n =>
      rw [zpow_negSucc,zpow_negSucc,inv_inj] at e
      exact FoldRigidity.unique_root (by omega) e
  rw [hu,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,inv_mul_cancel_right]

end
end Burau4.Compass.Signal.Band.Spectrum
