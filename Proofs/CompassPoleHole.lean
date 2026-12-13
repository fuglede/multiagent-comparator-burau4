import Proofs.CompassPoleQuadratic

/-! Eliminate the exponent of an unknown interior power using the signs at minus one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def twoRoots (p a x : ℤ) := roots p a (2*x) ++ roots p (-a) (2*x-1)

theorem roots_rate {i k p a x : ℤ} (hk : k ≠ 0) (hp : k*penalty i = p)
    (ha : 2*rate i k*(i/2+x) = a) : i ∈ twoRoots p a x := by
  rw [twoRoots,List.mem_append]
  rcases (crossing i).tag with h|h
  · have hm : 2*(i/2) = i := by omega
    left; apply roots_mem hk hp
    rw [rate,h] at ha
    linear_combination ha - k*hm
  · have hm : 2*(i/2) = i-1 := by omega
    right; apply roots_mem hk hp
    rw [rate,h] at ha
    linear_combination -ha - k*hm

def oddCenter (s t : Data) := (t.c*t.e-s.c)/2

theorem odd_hole {i k : ℤ} {s t : Data} (ht : t.e=1 ∨ t.e= -1) (hk : parity k= -1)
    (h : viable (join (join s (datum i k)) t)) : i/2 = oddCenter s t := by
  have a := h.1
  simp only [join,datum,block,hk] at a
  unfold oddCenter
  rcases ht with e|e <;> rw [e] at a ⊢ <;> omega

def mixedP (s t : Data) := s.p*t.e+2*s.u*t.c+s.e*t.p
def mixedQ (s t : Data) := s.q*t.e+2*s.c*t.a+t.q

theorem even_hole {i k : ℤ} {s t : Data} (ht : t.e=1 ∨ t.e= -1) (hk : parity k=1)
    (h : viable (join (join s (datum i k)) t)) :
    2*rate i k*(i/2+s.c) = (mixedQ s t - mixedP s t)*t.e ∨
    2*rate i k*(i/2+s.c) = (mixedQ s t + mixedP s t)*t.e := by
  have v := h.2
  simp only [join,datum,block,hk,sub_self,mul_zero,zero_mul,add_zero,zero_add,mul_one] at v
  unfold mixedQ mixedP
  rcases v with v|v
  · left
    rcases ht with e|e <;> rw [e] at v ⊢ <;> first | linear_combination v | linear_combination -v
  · right
    rcases ht with e|e <;> rw [e] at v ⊢ <;> first | linear_combination v | linear_combination -v

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
