import Proofs.CompassBalanceReset

/-! A tie adds a square to the determinant. Exact cancellation enters the even case. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

variable {v : Col} {h a b c d : ℤ}

theorem tied (f : Double v (h+1) a (c+a)) (y : Jet v.y (h+1) (-b) (-d))
    (ha : a≠0) (p : 0 < c*b-a*d) : Control (Col.step v) := by
  have t := close y f.c
  by_cases e : a=b
  · subst b
    rw [sub_self,add_zero] at t
    have u := wedge_drop ha p
    have n : c+a-d ≠ 0 := by
      intro z
      have := u.1
      simp [z] at this
    exact from_even (t.drop n) f.x.mark (by omega) (by omega) u
  have g : a-b≠0 := sub_ne_zero.mpr e
  apply from_odd (t.face g) t.c f.x (by omega) (by omega) ha
  nlinarith [sq_nonneg a]

theorem jump_odd {i : ℤ} (f : Double v (h+1) a (c+a)) (y : Jet v.y i (-b) (-d))
    (ha : a≠0) (hb : b≠0) (e : h+2 < i) (r : (i-h)%2=1)
    (p : 0 < c*b-a*d) : Control (Col.step v) := by
  have g := ahead (v:=v) y (f.c.mark.cap.mono (by omega))
  apply from_odd (g.face (neg_ne_zero.mpr hb)) g.c f.x (by omega) (by omega) ha
  nlinarith

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
