import Proofs.CompassGateRim

/-! The two paths through a middle transverse factor cannot cancel at both extreme coefficients. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

open Flank

variable {a b c d e f g h i j k l m n p q : R}

theorem Tip.survives {s t : ℤ} (x : Tip a s) (y : Tip b t) (u : s≠t) :
    a+b ≠ 0 ∧ high a-1 ≤ high (a+b) := by
  obtain ⟨_,_,r⟩ := x
  obtain ⟨_,_,v⟩ := y
  rw [top_high r]
  exact survive r v u

theorem rim_path (r : Rim e f g h) (s : Rim i j k l) (t : Rim m n p q) (z : ℤ) :
    h*l*p + g*T z*m ≠ 0 ∧ high (h*l*p)-1 ≤ high (h*l*p + g*T z*m) := by
  obtain ⟨_,_,_,_,u,v⟩ := r
  obtain ⟨_,o,_,_,_,w⟩ := s
  obtain ⟨_,_,x,_,y,_⟩ := t
  exact ((v.mul w).mul y).survives ((u.mul (tip_T _)).mul x) (by omega)

theorem wide_path (r : Sheet e f g h) (s : Sheet i j k l) (t : Sheet m n p q) (z : ℤ) :
    h*l*p + g*T z*m ≠ 0 ∧
      width h + width l + width p - 2 ≤ width (h*l*p + g*T z*m) := by
  obtain ⟨a,b⟩ := rim_path r.hi s.hi t.hi z
  have v := (rim_path r.lo s.lo t.lo (-z)).2
  obtain ⟨_,_,_,_,_,u⟩ := r.hi
  obtain ⟨_,_,_,_,_,w⟩ := s.hi
  obtain ⟨_,_,_,_,y,_⟩ := t.hi
  refine ⟨a,?_⟩
  rw [← width_mul u.ne w.ne,← width_mul (mul_ne_zero u.ne w.ne) y.ne,width,width,
    map_add,map_mul,map_mul,map_mul,map_mul,invert_T]
  omega

theorem bridge (a₁ : Sheet a b c d) (a₂ : Sheet e f g h) (a₃ : Sheet i j k l)
    (a₄ : Sheet m n p q) (y z : ℤ) :
    b*(h*l*p + g*T z*m) + a*T y*j*p ≠ 0 := by
  obtain ⟨ne,w⟩ := wide_path a₂ a₃ a₄ z
  obtain ⟨_,_,u,v,_⟩ := a₁.hi
  obtain ⟨_,_,_,f',_⟩ := a₃.hi
  obtain ⟨_,_,_,_,g',_⟩ := a₄.hi
  have e := (tip_T y).ne
  intro t
  have hh := congrArg width (eq_neg_of_add_eq_zero_left t)
  have neg (x : R) : width (-x)=width x := by
    by_cases h : x=0
    · simp [h]
    obtain ⟨_,_,a,_⟩ := finite_ends h
    rw [(measure a.neg).2.1,(measure a).2.1]
  rw [neg,width_mul v.ne ne,width_mul (mul_ne_zero (mul_ne_zero u.ne e) f'.ne) g'.ne,
    width_mul (mul_ne_zero u.ne e) f'.ne,width_mul u.ne e,(measure (ends_T y)).2.1] at hh
  obtain ⟨x₁,x₂,_⟩ := a₁.range
  have x₃ := a₂.range.2.2.2
  have x₄ := a₃.range.2.1
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
