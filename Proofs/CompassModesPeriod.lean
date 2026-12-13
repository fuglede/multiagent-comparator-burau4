import Proofs.CompassModesTranslate

/-! A periodic family of conjugate powers also detects the translation exponent. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section


open NormalizedReflectionFrame

theorem cross_kernel {k : ℤ} (e : rho (foldFree (crossGen^k))=1) : k=0 := by
  have a : rho (foldFree (exchange (crossGen^k)))=1 :=
    (Nielsen.reword_ker [.swapBasis] _).mpr e
  have b : X (exchange (crossGen^k)) = X 1 := rho_eq.mpr (by simpa only [map_one] using a)
  rw [map_zpow,exchange_b,axis_matrix,X_one] at b
  have h := congrArg (fun m => m 1 1) b
  have t : (T k:R) = 1 := by simpa [diagonalStep] using h
  exact (peak_T k).unique (t.symm ▸ peak_one)

variable {α : Type}

def periodic (m : ℤ) (r u : α → ℤ) : FreeGroup (Option α) →* F2 :=
  FreeGroup.lift fun d => d.elim (crossGen^m) (fun i => generator (r i) (u i))

theorem periodic_copies (m : ℤ) (r u : α → ℤ) (x : FreeGroup (ℤ × α)) :
    periodic m r u (copies x) =
    familyMap (fun d => m*d.1+r d.2) (fun d => u d.2) x := by
  apply FreeGroup.lift_unique ((periodic m r u).comp copies)
  rintro ⟨k,i⟩
  simp only [MonoidHom.comp_apply,copies,translation,periodic,FreeGroup.lift_apply_of,
    map_mul,map_zpow,Option.elim_none,Option.elim_some,generator,← zpow_mul]
  group

theorem periodic_injective {M : ℤ × α → Modulus} {m : ℤ} {r u : α → ℤ} (hm : m≠0)
    (p : Clusters M (fun d : ℤ × α => m*d.1+r d.2) (fun d => u d.2)) :
    Function.Injective ((rho.comp foldFree).comp (periodic m r u)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro w hw
  change rho (foldFree (periodic m r u w)) = 1 at hw
  change w = 1
  obtain ⟨x,k,rfl⟩ := rewrite_source w
  have z : periodic m r u translation = crossGen^m := by simp [translation,periodic]
  rw [map_mul,periodic_copies,map_zpow,z,← zpow_mul,map_mul,map_mul] at hw
  have hx : x=1 := by
    by_contra hn
    apply p.off_axis hn (-(m*k))
    rw [zpow_neg,map_inv,map_inv]
    exact eq_inv_of_mul_eq_one_left hw
  rw [hx,map_one,map_one,map_one,one_mul] at hw
  have hk := (mul_eq_zero.mp (cross_kernel hw)).resolve_left hm
  simp [hx,hk]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
