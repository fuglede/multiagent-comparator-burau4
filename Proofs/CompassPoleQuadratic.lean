import Proofs.CompassPolePair

/-! An explicit list of at most two labels from a quadratic and a linear reading. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def roots (p a d : ℤ) : List ℤ :=
  if a = 0 then [-d] else
    let r := Int.sqrt ((a+p)^2 + 4*a*p*d)
    [(a+p+r)/(2*a),(a+p-r)/(2*a)]

theorem roots_length (p a d : ℤ) : (roots p a d).length ≤ 2 := by
  rw [roots]; split <;> simp

theorem roots_mem {i k p a d : ℤ} (hk : k ≠ 0) (hp : k*penalty i = p)
    (ha : k*(i+d) = a) : i ∈ roots p a d := by
  rw [roots]
  split
  next h =>
    rw [h] at ha
    have := (mul_eq_zero.mp ha).resolve_left hk
    simp; omega
  next h =>
    have e : (a+p)^2 + 4*a*p*d = (2*a*i-(a+p)) * (2*a*i-(a+p)) := by
      rw [← hp,← ha,penalty]; ring
    rw [e,Int.sqrt_eq,Int.natCast_natAbs]
    have hn : 2*a ≠ 0 := mul_ne_zero (by decide) h
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases le_total 0 (2*a*i-(a+p)) with h|h
    · left
      rw [abs_of_nonneg h,show a+p+(2*a*i-(a+p)) = 2*a*i by ring,Int.mul_ediv_cancel_left i hn]
    · right
      rw [abs_of_nonpos h,show a+p- -(2*a*i-(a+p)) = 2*a*i by ring,Int.mul_ediv_cancel_left i hn]

def liftIndices (p : ℤ) (l : List ℤ) : List (ℤ × ℤ) :=
  l.map fun i => (i,p/penalty i)

theorem lift_mem {i k p : ℤ} {l : List ℤ} (hi : i ≠ 0) (ho : i ≠ 1)
    (hp : k*penalty i = p) (e : i ∈ l) : (i,k) ∈ liftIndices p l := by
  apply List.mem_map.mpr
  have hn : penalty i ≠ 0 := mul_ne_zero hi (sub_ne_zero.mpr ho)
  exact ⟨i,e,by rw [← hp,Int.mul_ediv_cancel k hn]⟩

theorem square_sign {e : ℤ} (s : e=1 ∨ e= -1) : e*e=1 := by rcases s with rfl|rfl <;> decide

theorem data_sign (w : Walk) : (collectData w).e = 1 ∨ (collectData w).e = -1 := by
  induction w with
  | nil => exact .inl rfl
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    simp only [collectData,join,datum,block]
    rcases signs (sign d) with e|e <;> rw [e] <;> omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
