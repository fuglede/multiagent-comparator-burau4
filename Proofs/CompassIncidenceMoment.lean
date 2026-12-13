import Proofs.CompassIncidenceCriterion

/-! The direction predicted by the first nonzero coefficient at one has an integral slope. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

structure Local (p : Coord) (k : ℤ) : Prop where
  value : mom 0 (p.1+p.2) = 0
  first : mom 1 (p.1+p.2) = k*mom 0 p.1
  second : mom 0 p.1 = 0 → mom 2 (p.1+p.2) = 2*k*mom 1 p.1

theorem local_line {p : Coord} (h : onLine p) : Local p 0 := by
  unfold onLine at h
  constructor <;> simp [h]

theorem Local.move {p : Coord} {k : ℤ} (h : Local p k) (i : ℤ) : Local (turn i p) (k+i) := by
  obtain ⟨a,b,c⟩ := h
  simp only [map_add] at a b c
  constructor <;>
    simp only [turn,map_add,second_mul,(moments_mul _ _).1,(moments_mul _ _).2,
      mom_t,pow_zero,pow_one,one_mul]
  · exact a
  · linear_combination b
  · intro he
    rw [he]
    linear_combination c he

theorem local_mirror {p : Coord} (h : mom 0 (p.1+p.2) = 0) :
    mom 0 (mirror p).1 = mom 0 p.1 ∧ mom 0 ((mirror p).1 + (mirror p).2) = 0 ∧
    mom 1 ((mirror p).1 + (mirror p).2) = -mom 1 (p.1+p.2) - mom 0 p.1 := by
  rw [map_add] at h
  simp only [mirror,B,C',P,Sides.S,neg_zero,T_zero,one_mul,mul_one,map_add,map_neg,map_sub,
    (moments_mul _ _).1,(moments_mul _ _).2,mom_t,m_zero,m_one,pow_zero,pow_one]
  omega

theorem Local.flip {p : Coord} {k : ℤ} (h : Local p k) : Local (mirror p) (-k-1) := by
  obtain ⟨e,u,v⟩ := local_mirror h.value
  refine ⟨u,?_,?_⟩
  · rw [e,v,h.first]; ring
  intro hi
  rw [e] at hi
  have hj : mom 0 p.2 = 0 := by simpa [hi] using h.value
  have a := h.first
  have b := h.second hi
  rw [hi,mul_zero,map_add] at a
  rw [map_add] at b
  simp only [mirror,B,C',P,Sides.S,neg_zero,T_zero,one_mul,mul_one,map_add,map_neg,map_sub,
    second_mul,(moments_mul _ _).1,(moments_mul _ _).2,mom_t,m_zero,m_one,m_two,
    pow_zero,pow_one,hi,hj]
  linear_combination -b + (-8*k-4)*a

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
