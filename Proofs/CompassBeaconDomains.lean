import Proofs.CompassBeaconRead

/-! A nonzero peripheral power moves a balanced vector strictly outside the central interval. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y : F2} {v : Vec} {a b d k i j : ℤ}

def Ready (x y : F2) (v : Vec) :=
  ∃ i j : ℤ, Col.Peak (read x v) i ∧ Col.Peak (rest x y v) j ∧
    |j-i-high (link y x)|≤2

def Apart (x y : F2) (v : Vec) :=
  ∃ i j : ℤ, Col.Peak (read x v) i ∧ Col.Peak (rest x y v) j ∧
    2 < |j-i-high (link y x)|

theorem Apart.not_ready (h : Apart x y v) : ¬Ready x y v := by
  obtain ⟨i,j,r,t,s⟩ := h
  rintro ⟨l,m,u,w,z⟩
  rw [← r.unique u,← t.unique w] at z
  exact s.not_ge z

theorem Ready.move (h : Ready x y v) (u : k≠0) : Apart x y (act x k v) := by
  obtain ⟨i,j,r,t,s⟩ := h
  have p := r.shift (4*k)
  have q := t.shift (-2*k)
  rw [← scale x _ 4 (read_step x)] at p
  rw [← scale x _ (-2) (rest_step x y)] at q
  refine ⟨_,_,p,q,?_⟩
  rw [abs_eq_max_neg] at s ⊢
  omega

theorem Ready.start (e : Edge x y a b d) : Ready x y (point y) := by
  have t : rest x y (point y)=minor x y := by
    change base*link y y-link y x*link x y=_
    rw [self_link,mul_comm (link y x)]; rfl
  refine ⟨a,d,e.out,t.symm ▸ e.cross,?_⟩
  have := e.lower
  have := e.upper
  rw [e.back.high_eq,abs_eq_max_neg]
  omega

theorem unready (x y : F2) : ¬Ready x y (point x) := by
  rintro ⟨_,_,_,p,_⟩
  apply p.ne
  change base*link y x-link y x*link x x=0
  rw [self_link,mul_comm,sub_self]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
