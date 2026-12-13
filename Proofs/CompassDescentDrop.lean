import Proofs.CompassDescentPeak

/-! A strict drop at one end requires equality of the top two incoming coefficients. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {v : Col} {h i a : ℤ}

theorem vanishing (z : Col.Cap v.c h) (e : Col.Cap (Col.step v).c (h-1)) :
    Col.Cap (v.y+v.c) (h-2) := by
  have t : previous v.swap=(Col.step v).c := rfl
  have g : Col.Cap (C' 0*(v.y+v.c)) (h-1) := by
    rw [previous_eq] at t
    change C' 0*(v.y+v.c)+T (-1)*v.c=(Col.step v).c at t
    rw [show C' 0*(v.y+v.c)=(Col.step v).c + -(T (-1)*v.c) by rw [← t]; ring]
    exact e.add (z.shift (-1)).neg le_rfl (by omega)
  by_cases n : v.y+v.c=0
  · rw [n]; exact cap_zero _
  obtain ⟨j,l,y,_⟩ := finite_ends n
  have u : Col.Peak (C' 0) 1 := ends_reflection.2.2.1.hi
  have m : Col.Peak (v.y+v.c) j := y.hi
  have := (u.mul m).le g
  exact m.cap.mono (by omega)

theorem falls_iff (z : Col.Peak v.c h) :
    Col.Cap (Col.step v).c (h-1) ↔ Col.Cap (v.y+v.c) (h-2) := by
  refine ⟨vanishing z.cap,fun g => ?_⟩
  change Col.Cap (previous v.swap) _
  rw [previous_eq]
  have u : Col.Cap (C' 0) 1 := ends_reflection.2.2.1.hi.le
  exact (u.mul g).add (z.cap.shift (-1)) (by omega) (by omega)

theorem matched (z : Col.Peak v.c h) (g : Col.Cap (Col.step v).c (h-1)) :
    Col.Peak v.y h := by
  have e := vanishing z.cap g
  have u := z.neg.after e (by omega)
  simpa only [add_neg_cancel_right] using u

theorem unit_rise (z : Col.Peak v.c h) (r : Col.Peak v.dual.c i)
    (e : Col.Cap (Col.step v).c (h-1))
    (s : ∃ m n, Col.Cap v.y m ∧ Col.Cap v.dual.y n ∧ m+n<h+i) :
    Col.Peak (Col.step v).dual.c (i+1) := by
  obtain ⟨m,n,f,g,t⟩ := s
  have := (matched z e).le f
  rw [dual_step]
  exact (dominated (g.mono (by omega)) r).2

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
