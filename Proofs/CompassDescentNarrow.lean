import Proofs.CompassDescentNorm

/-! Matching extreme coefficients on both sides force the other entry to be strictly narrower. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {v : Col} {h i a b : ℤ}

theorem narrow_cap (u : Orbit v) (f : Face v h a) (g : Face v.dual i b) :
    Col.Cap (sq v.y) (h+i-1) := by
  have large := u.wide (f.x.peak (neg_ne_zero.mpr f.ne)) (g.x.peak (neg_ne_zero.mpr g.ne))
  have p := f.x.mul g.x
  rw [neg_mul_neg] at p
  have q := f.c.mul g.c
  have top : Mark (v.c*v.dual.c - v.x*v.dual.x) (h+i) 0 := by
    have r : Mark (-(v.x*v.dual.x)) (h+i) (-(a*b)) :=
      ⟨p.cap.neg,by simp [p.coeff]⟩
    simpa only [sub_eq_add_neg,add_neg_cancel] using q.add r
  have cap := (show Jet _ _ 0 _ from ⟨top,rfl⟩).drop.cap
  have e : sq v.y = (v.c*v.dual.c - v.x*v.dual.x) +
      T (-2)*(v.c*v.dual.c) + Sides.S := by
    have t : T (-2)*T 1 = (T (-1) : R) := (T_add _ _).symm
    rw [show T (-2)*(v.c*v.dual.c)=T (-1)*sq v.c by
      simp only [Col.dual,sq]; rw [mul_left_comm v.c,← mul_assoc,t]]
    have z := u.norm
    simp only [Sides.S,sq,Col.dual] at z ⊢
    linear_combination z
  have s : Col.Cap Sides.S 1 :=
    ((ends_T 1).neg.add (ends_T (-1)).neg (by decide) (by decide)).hi.le
  rw [e]
  exact (cap.add (q.cap.shift (-2)) le_rfl (by omega)).add s le_rfl (by omega)

theorem Orbit.pair (u : Orbit v) (f : Face v h a) (g : Face v.dual i b) : Balance.Paired v := by
  by_cases z : v.y=0
  · exact ⟨h,i,h-1,i-1,same_level f,same_level g,by rw [z]; exact cap_zero _,
      by simp [Col.dual,z]; exact cap_zero _,by omega⟩
  obtain ⟨m,n,e,_⟩ := finite_ends z
  have l := (Col.Peak.mul (show Col.Peak v.y m from e.hi)
      (show Col.Peak (invert v.y) n from e.lo)).le (narrow_cap u f g)
  exact ⟨h,i,m,n,same_level f,same_level g,e.hi.le,e.lo.le,by omega⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
