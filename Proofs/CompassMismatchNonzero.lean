import Proofs.CompassMismatchFamily

/-! A nonzero unmatched coefficient exists at any proposed letter, at both Laurent ends. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

variable {b : Bool} {v : Col} {w : Walk} {p q : Parity.Letter}

theorem residual_ne (a : Orbit v) (b : Bool) :
    (Parity.side b v).y+(Parity.side b v).c≠0 := by
  intro z
  let f : R →+* ℤ := eval₂ (RingHom.id _) (-1 : ℤˣ)
  have t : f (T 1)= -1 := by
    rw [show f=eval₂ (RingHom.id _) (-1 : ℤˣ) from rfl,eval₂_T,zpow_one]; rfl
  have u : f (T (-1))= -1 := by
    rw [show f=eval₂ (RingHom.id _) (-1 : ℤˣ) from rfl,eval₂_T,zpow_neg_one]; rfl
  have h : f (B 0)=0 := by simp [B,u]
  obtain ⟨x,g⟩ := a.left
  obtain ⟨y,k⟩ := a.right
  have c : f v.c=0 := by
    cases b
    · change v.y+v.c=0 at z
      simpa [k,h] using congrArg f z
    change invert v.y+T 1*invert v.c=0 at z
    have e := congrArg invert z
    have inv (x : R) : invert (invert x)=x := by ext i; simp [invert_apply]
    simp [invert_T,inv] at e
    simpa [k,h,u] using congrArg f e
  have n := congrArg f a.norm
  simp only [sq,g,k,map_add,map_mul,h,zero_mul,mul_zero,add_zero,Sides.S,map_neg,t,u,c] at n
  omega

theorem error_ne (b : Bool) (p q : Parity.Letter) (w : Walk) :
    errorAt b p q w≠0 := by
  have u := residual_ne ((point_orbit q w).move (changeDir p q) (disp p q)) b
  rw [errorAt,← incoming_c (p:=p),incoming]
  cases b
  · exact u
  simp only [Parity.side,ite_true,dual_pivot] at u
  exact u

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
