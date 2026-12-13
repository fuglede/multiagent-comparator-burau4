import Proofs.CompassDescentLoss

/-! Recovery excludes every cut into two words of the same mode, with no bound on length. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

open NormalizedReflectionFrame Flank Nielsen
variable {b strict : Bool} {v w : Walk}

theorem Recover.exclude (a : Recover b strict v) (c : Recover b strict (reverseSigns w))
    (h : Kernel (v++w)) : False := by
  have t := kernel_eq h
  rw [Y_append,map_mul,map_mul] at t
  have e : rho (foldFree (Y v))=rho (foldFree (Y (reverseSigns w))) := by
    rw [Y_reverse,map_inv,map_inv]
    exact (eq_inv_of_mul_eq_one_left t)
  have f := a.unique c (output_equal e)
  apply h.1
  rw [Y_append,f,Y_reverse,inv_mul_cancel]

def barred (w : Walk) :=
  ∀ (u v : Walk) (b strict : Bool), w=u++v → Recover b strict u →
    ¬Recover b strict (reverseSigns v)

theorem barred_kernel (a : Kernel w) : barred w := by
  rintro u v b strict rfl x y
  exact x.exclude y a

theorem losses (a : Kernel w) (red : FreeGroup.IsReduced w) (b : Bool) : lost b w := by
  apply first_drop red
  cases w with
  | nil => exact (a.1 (map_one exchange)).elim
  | cons p w =>
    intro h
    have := closed_start (kernel_eq a) b
    have := h [] p w rfl
    omega

def filterWalk (w : Walk) := barred w ∧
  (FreeGroup.IsReduced w → located w ∧ ∀ b, lost b w)

theorem filter_kernel (a : Kernel w) : filterWalk w :=
  ⟨barred_kernel a,fun r => ⟨kernel_located a r,losses a r⟩⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
