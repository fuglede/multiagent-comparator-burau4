import Proofs.CompassBeaconLeading

/-! An auxiliary height from the ratio of adjacent Laurent coefficients. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y : F2} {v : Vec} {a b k i j l m c d : ℤ}

structure Rise (i j l m k : ℤ) (n : ℕ) : Prop where
  height : i+2*n ≤ j
  bound : i+2*l+8*k ≤ j+2*m
  strict : i+2*l+8*k = j+2*m → l+n ≤ m

theorem Rise.trans {u w p : ℤ} {s t : ℕ}
    (h : Rise i j l m k s) (g : Rise j u m w p t) : Rise i u l w (p+k) (s+t) := by
  obtain ⟨_,_,a⟩ := h
  obtain ⟨_,_,b⟩ := g
  exact ⟨by omega,by omega,by intro; specialize a (by omega); specialize b (by omega); omega⟩

def Jet (x y : F2) (v : Vec) (l : ℤ) :=
  ∃ a b i j c d m : ℤ, Narrow x y a b ∧ Top (read x v) i c l ∧
    Top (rest x y v) j d m ∧ ((j-i=b ∧ m=l) ∨ (j-i=b+2 ∧ m=l-2))

theorem Narrow.high (e : Narrow x y a b) : high (link x y)=a := by
  rw [e.out,(peak_T a).neg.high_eq]

theorem Narrow.start (e : Narrow x y a b) : Jet x y (point y) 0 := by
  have t : rest x y (point y)=minor x y := by
    change base*link y y-link y x*link x y=_
    rw [self_link,mul_comm (link y x)]; rfl
  have r : Top (read x (point y)) a (-1) 0 := by
    change Top (link x y) _ _ _
    rw [e.out]; exact (top_T a).neg
  have := e.sum
  exact ⟨_,_,_,_,_,_,_,e,r,t.symm ▸ e.minor_top,.inr ⟨by omega,rfl⟩⟩

theorem Jet.read_top (h : Jet x y v l) : ∃ i c, Top (read x v) i c l := by
  obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := h
  exact ⟨_,_,r⟩

theorem Narrow.powers (e : Narrow x y a b) :
    Top (link x y) a (-1) 0 ∧ Top (link y x) b (-1) 0 := by
  rw [e.out,e.back]
  exact ⟨(top_T a).neg,(top_T b).neg⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
