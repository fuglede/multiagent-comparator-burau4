import Proofs.CompassBandVertex

/-! A transverse column cannot share the vertex eigenvalue unless that eigenvalue is one. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven Matrix

private theorem combine {m n y z : ℤ} (h : y+z ≠ 0)
    (a : (m-9*n)*y + (-12*n)*z = y*(-m+n))
    (b : 6*n*y + 8*n*z = z*(-m+n)) : m = n := by
  have he : 12*(y+z)^2*(m-n) = 0 := by
    linear_combination (6*y+8*z)*a + (8*y+12*z)*b
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (by decide) (pow_ne_zero _ h)))

def Eigen (f : F2) (u v : R) : Prop :=
  X f 1 1 * u + X f 1 2 * v = u * X f 0 0 ∧
  X f 2 1 * u + X f 2 2 * v = v * X f 0 0

theorem scalar_one {f : F2} {u v : R} (a : Vertex f)
    (h : Eigen f u v) (hu : mom 0 u = 0) (hv : mom 0 v = 0)
    (ht : mom 1 u + mom 1 v ≠ 0) : X f 0 0 = 1 := by
  obtain ⟨m,n,he,p,q,r,s⟩ := a.data
  have val (i j : Fin 3) : mom 0 (X f i j) = (1:Mat) i j :=
    congrArg (fun Z : Mat => Z i j) a.base
  change mom 1 (X f 1 1) = _ at p
  change mom 1 (X f 1 2) = _ at q
  change mom 1 (X f 2 1) = _ at r
  change mom 1 (X f 2 2) = _ at s
  have b := congrArg (mom 2) h.1
  have c := congrArg (mom 2) h.2
  simp [map_add,second_mul,he,hu,hv,p,q,r,s,val,mom_t] at b c
  have hm := combine (m := m) (n := n) ht (by nlinarith) (by nlinarith)
  rw [he,hm,neg_add_cancel,T_zero]

theorem eigen_of_intertwine {f g x : F2} (a : Vertex f) (b : Vertex g) (hx : V x = 1)
    (he : X f * X x = X x * X g) : Eigen f (X x 1 0) (X x 2 0) := by
  have hn : X x 0 0 ≠ 0 := by
    have hu : mom 0 (X x 0 0) = 1 := congrArg (fun M : Mat => M 0 0) hx
    intro h; simp [h] at hu
  have e (i : Fin 3) := congrArg (fun M : Burau4.M => M i 0) he
  have h₀ := e 0
  have h₁ := e 1
  have h₂ := e 2
  simp [Matrix.mul_apply,Fin.sum_univ_three,a.top.1,a.top.2,a.side.1,a.side.2,
    b.side.1,b.side.2] at h₀ h₁ h₂
  rw [mul_comm (X f 0 0)] at h₀
  rw [Eigen,mul_left_cancel₀ hn h₀]
  exact ⟨h₁,h₂⟩

end
end Burau4.Compass.Signal.Band
