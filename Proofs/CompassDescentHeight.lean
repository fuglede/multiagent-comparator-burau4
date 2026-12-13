import Proofs.CompassDescentReversal

/-! Neither height of the last entry ever reaches minus infinity. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

theorem Orbit.ne {v : Col} (u : Orbit v) : v.c≠0 := by
  intro z
  let f : R →+* ℤ := eval₂ (RingHom.id _) (-1 : ℤˣ)
  have a : f (T 1)= -1 := by
    rw [show f=eval₂ (RingHom.id _) (-1 : ℤˣ) from rfl,eval₂_T,zpow_one]; rfl
  have b : f (T (-1))= -1 := by
    rw [show f=eval₂ (RingHom.id _) (-1 : ℤˣ) from rfl,eval₂_T,zpow_neg_one]; rfl
  have h : f (B 0)=0 := by simp [B,b]
  obtain ⟨x,g⟩ := u.left
  obtain ⟨y,k⟩ := u.right
  have e := congrArg f u.norm
  simp only [sq,g,k,z,map_add,map_mul,map_zero,h,zero_mul,mul_zero,add_zero,Sides.S,map_neg,a,b] at e
  omega

def height (b : Bool) (w : Walk) := high (observed b w)

theorem measured (b : Bool) (w : Walk) : Col.Peak (observed b w) (height b w) := by
  unfold height
  cases w with
  | nil => rw [(observed_empty b).high_eq]; exact observed_empty b
  | cons p w =>
    have n : observed b (p::w) ≠ 0 := by
      rw [c_point]
      have h := (point_orbit p w).ne
      cases b
      · exact h
      exact mul_ne_zero (peak_T 1).ne (fun t => h (invert.injective (t.trans (map_zero _).symm)))
    obtain ⟨i,j,e,_⟩ := finite_ends n
    have t : Col.Peak (observed b (p::w)) i := e.hi
    rw [t.high_eq]; exact t

theorem previous_observed (b : Bool) (p : Parity.Letter) (w : Walk) :
    previous (side b (point p w))=observed b w := by
  cases w with
  | nil =>
    rw [point_start,observed,show Y []=1 from map_one exchange]
    have g : output 1=Gate.origin := by simp [output,Gate.origin,Gate.tailCol,X_one]
    rw [g]
    cases b
    · exact undo _
    simp only [Parity.side,ite_true,dual_step,undo]
  | cons q w =>
    rw [c_point,point_move,side_move,undo]
    cases changeDir p q <;> rfl

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
