import Proofs.CompassVertexSplit

/-! Bound the separation of eigenvalue exponents using the first derivative at one. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven Matrix

theorem T_inj {i j : ℤ} (h : (T i : R) = T j) : i = j := by
  simpa [mom_t] using congrArg (mom 1) h

/-- The gap at infinity is constrained by the first-order action at one. -/
theorem Split.gap {f : F2} {k p : ℤ} (a : Vertex f) (h : Split f k p) :
    (2*p-k)^2 ≤ 9*k^2 := by
  obtain ⟨m,n,he,b,c,d,e⟩ := a.data
  have hk : k = m-n := by
    have := T_inj (he.symm.trans h.line)
    omega
  have val (i j : Fin 3) : mom 0 (X f i j) = (1:Mat) i j :=
    congrArg (fun Z : Mat => Z i j) a.base
  change mom 1 (X f 1 1) = _ at b
  change mom 1 (X f 1 2) = _ at c
  change mom 1 (X f 2 1) = _ at d
  change mom 1 (X f 2 2) = _ at e
  have hd := congrArg (mom 2) (plane_det a h.line)
  have ht := congrArg (mom 2) h.trace
  subst k
  simp [plane,second_mul,b,c,d,e,val,mom_t] at hd ht
  have eq : (2*p-(m-n))^2 = 9*(m-n)^2 - 8*(m+n)^2 := by
    linear_combination 2*hd - 2*ht
  rw [eq]
  nlinarith [sq_nonneg (m+n)]

end
end Burau4.Compass.Signal.Band.Spectrum
