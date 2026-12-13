import Proofs.CompassBeaconTrace

/-! The two transition thresholds differ by at most two at any pair of distinct images. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y : F2} {a b d : ℤ}

theorem minor_bar (x y : F2) : invert (minor x y)=minor x y := by
  have t : invert base=base := by rw [base,map_add,map_one,bar_S]
  rw [minor,map_sub,map_mul,t,map_mul,← link_bar,← link_bar,mul_comm (link y x)]

structure Edge (x y : F2) (a b d : ℤ) : Prop where
  out : Col.Peak (link x y) a
  back : Col.Peak (link y x) b
  cross : Col.Peak (minor x y) d
  lower : a+b-2 ≤ d
  upper : d ≤ a+b+2

theorem Edge.flip (h : Edge x y a b d) : Edge y x b a d := by
  refine ⟨h.back,h.out,minor_symm x y ▸ h.cross,?_,?_⟩ <;> rw [add_comm b a]
  · exact h.lower
  exact h.upper

theorem edge (h : X (square x)≠X (square y)) : ∃ a b d, Edge x y a b d := by
  obtain ⟨a,b,t,n⟩ := finite_ends (link_ne x y)
  obtain ⟨d,k,u,m⟩ := finite_ends (minor_ne h)
  have out : Col.Peak (link x y) a := t.hi
  have back : Col.Peak (link y x) b := by rw [link_bar]; exact t.lo
  have cross : Col.Peak (minor x y) d := u.hi
  have p := u.lo
  rw [minor_bar] at p
  have := cross.unique p
  have q := (show Col.Peak base 1 from base_ends.hi).mul (show Col.Peak base 1 from base_ends.hi)
  have l := out.mul back
  have s : d≤max 2 (a+b) := by
    apply cross.le
    rw [minor,sub_eq_add_neg]
    exact q.cap.add l.cap.neg (by omega) (by omega)
  have w : a+b≤max 2 d := by
    apply l.le
    rw [show link x y*link y x=base*base + -minor x y by rw [minor]; ring]
    exact q.cap.add cross.cap.neg (by omega) (by omega)
  exact ⟨a,b,d,out,back,cross,by omega,by omega⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
