import Proofs.CompassBeaconDomains

/-! Changing the active pole sends each outer interval back into the central interval. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y : F2} {v : Vec} {a b d k i j : ℤ}

theorem clear_base {f : R} (e : Col.Peak (base*f) i) : Col.Peak f (i-1) := by
  obtain ⟨j,l,t,_⟩ := finite_ends (show f≠0 by intro z; exact e.ne (by rw [z,mul_zero]))
  have h : Col.Peak f j := t.hi
  have u := e.unique ((show Col.Peak base 1 from base_ends.hi).mul h)
  rwa [show i-1=j by omega]

theorem switch_first (x y : F2) (v : Vec) :
    base*read y v=rest x y v+link y x*read x v := by rw [rest,sub_add_cancel]

theorem switch_second (x y : F2) (v : Vec) :
    base*rest y x v=minor x y*read x v + -(link x y*rest x y v) := by
  rw [minor,rest,rest]; ring

theorem Edge.switch (e : Edge x y a b d) (t : Apart x y v) : Ready y x v := by
  obtain ⟨i,j,r,s,h⟩ := t
  rw [e.back.high_eq,abs_eq_max_neg] at h
  have := e.lower
  have := e.upper
  have u := e.back.mul r
  have w := e.cross.mul r
  have z := (e.out.mul s).neg
  unfold Ready
  rw [e.out.high_eq]
  by_cases q : j < b+i
  · have l := u.after s.cap q
    have m := w.add z.cap (by omega)
    rw [← switch_first] at l
    rw [← switch_second] at m
    exact ⟨_,_,clear_base l,clear_base m,by rw [abs_eq_max_neg]; omega⟩
  have l := s.add u.cap (by omega)
  have m := z.after w.cap (by omega)
  rw [← switch_first] at l
  rw [← switch_second] at m
  exact ⟨_,_,clear_base l,clear_base m,by rw [abs_eq_max_neg]; omega⟩

theorem Apart.switch (h : X (square x)≠X (square y)) (t : Apart x y v) : Ready y x v := by
  obtain ⟨_,_,_,e⟩ := edge h
  exact e.switch t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
