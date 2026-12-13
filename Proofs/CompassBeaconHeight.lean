import Proofs.CompassBeaconCells

/-! A height for switching poles includes the asymmetry of the directed link. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y : F2} {v : Vec} {a b d k i j : ℤ}

def height (x y : F2) (v : Vec) := 2*high (read x v)+high (link y x)

def Tight (x y : F2) (v : Vec) :=
  ∃ i j : ℤ, Col.Peak (read x v) i ∧ Col.Peak (rest x y v) j ∧
    (j-i=high (link y x) ∨ j-i=high (minor x y)-high (link x y))

theorem Edge.nonneg (e : Edge x y a b d) : 0≤a+b ∧ 0≤d := by
  have t := e.back
  rw [link_bar] at t
  have z : TurnDegrees.Ends (link x y) a b := ⟨e.out,t⟩
  have w : TurnDegrees.Ends (minor x y) d d := ⟨e.cross,by rw [minor_bar]; exact e.cross⟩
  have := (measure w).2.2.2
  exact ⟨(measure z).2.2.2,by omega⟩

theorem Edge.init (e : Edge x y a b d) : Tight x y (point y) := by
  have t : rest x y (point y)=minor x y := by
    change base*link y y-link y x*link x y=_
    rw [self_link,mul_comm (link y x)]; rfl
  exact ⟨a,d,e.out,t.symm ▸ e.cross,.inr (by rw [e.cross.high_eq,e.out.high_eq])⟩

theorem Edge.low (e : Edge x y a b d) (r : Col.Peak (read x v) i)
    (s : Col.Peak (rest x y v) j) (u : j-i < b-2) :
    Tight y x v ∧ height y x v=2*(b+i-1)+a := by
  have := e.lower
  have l := (e.back.mul r).after s.cap (by omega)
  have m := (e.cross.mul r).add (e.out.mul s).cap.neg (by omega)
  rw [← switch_first] at l
  rw [← switch_second] at m
  have w := clear_base l
  refine ⟨⟨_,_,w,clear_base m,.inr ?_⟩,?_⟩
  · rw [minor_symm,e.cross.high_eq,e.back.high_eq]; omega
  rw [height,w.high_eq,e.out.high_eq]

theorem Edge.high_side (e : Edge x y a b d) (r : Col.Peak (read x v) i)
    (s : Col.Peak (rest x y v) j) (u : b+2 < j-i) :
    Tight y x v ∧ height y x v=2*(j-1)+a := by
  have := e.upper
  have l := s.add (e.back.mul r).cap (by omega)
  have m := (e.out.mul s).neg.after (e.cross.mul r).cap (by omega)
  rw [← switch_first] at l
  rw [← switch_second] at m
  have w := clear_base l
  refine ⟨⟨_,_,w,clear_base m,.inl ?_⟩,?_⟩
  · rw [e.out.high_eq]; omega
  rw [height,w.high_eq,e.out.high_eq]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
