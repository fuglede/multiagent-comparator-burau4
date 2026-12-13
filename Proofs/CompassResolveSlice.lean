import Proofs.CompassResolveNorm

/-! The adjacent pivot has a dominant eigenform or equal middle and lower degrees. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

variable {v w : Col} {q : Modulus} {p f a b i j h k l : ℤ} {d : Bool}

theorem plus_swap (v : Col) : Col.plus v.swap = T 1*Col.minus v := by
  simp only [Col.plus,Col.minus,Col.swap]
  linear_combination -(v.y+(T 1+T (-1))*v.c)*Col.unit_T

theorem minus_swap (v : Col) : Col.minus v.swap = T (-1)*Col.plus v := by
  simp only [Col.plus,Col.minus,Col.swap]
  linear_combination -v.y*Col.unit_T

theorem flat_swap (v : Col) : Col.flat v.swap = Col.flat v := by
  simp only [Col.flat,Col.swap,add_comm v.y v.x]

theorem plus_fixed (v : Col) : Col.plus (change (-1) v) = Col.plus v := by
  simp only [Col.plus,Col.change,neg_neg,← mul_assoc,Col.unit_T,one_mul,add_comm v.x]

theorem minus_fixed (v : Col) : Col.minus (change 1 v) = Col.minus v := by
  simp only [Col.minus,Col.change,← mul_assoc,show T (-1)*T 1=(1:R) by
    rw [mul_comm,Col.unit_T],one_mul,add_comm v.x]

structure EvenAt (v : Col) (j : ℤ) : Prop where
  flat : Col.Peak (Col.flat v) j
  low : Col.Peak (Col.minus v) j

structure UpAt (v : Col) (j : ℤ) : Prop where
  flat : Col.Peak (Col.flat v) j
  up : Col.Peak (Col.plus v) (j+1)

theorem Gap.minus (e : Gap v p f) : EvenAt (change (-1) v) (1+f) := by
  constructor
  · rw [flat_unit,sub_eq_add_neg]
    have z := (peak_T 1).add peak_one.cap (by decide)
    exact (scalar_peak.mul e.flat).add (z.cap.mul e.low).neg (by omega)
  rw [minus_unit,sub_eq_add_neg]
  have z := scalar_peak.add (peak_T (-2)).cap (by decide)
  exact (z.mul e.flat).add (scalar_peak.cap.mul e.low).neg (by omega)

theorem Gap.plus (e : Gap v p f) : UpAt (change 1 v) p := by
  have t := e.reg
  have y := t.x.shift 1
  rw [show 1+(p-1)=p by omega] at y
  have x := t.y.shift (-1)
  constructor
  · exact (y.after x (by omega)).add (slope_mark.cap.mul t.c.cap) (by omega)
  have m := y.shift 1
  rw [add_comm 1] at m
  exact (m.after x (by omega)).add (long_mark.cap.mul t.c.cap) (by omega)



theorem Gap.left (e : Gap v p f) : EvenAt (pivot false (-1) v) p := by
  change EvenAt (change 1 v).swap _
  constructor
  · rw [flat_swap]; exact e.plus.flat
  rw [minus_swap]
  simpa only [show (-1:ℤ)+(p+1)=p by omega] using e.plus.up.shift (-1)

theorem Gap.right (e : Gap v p f) : UpAt (pivot false 1 v) (1+f) := by
  change UpAt (change (-1) v).swap _
  constructor
  · rw [flat_swap]; exact e.minus.flat
  rw [plus_swap]
  simpa only [show (1:ℤ)+(1+f)=1+f+1 by omega] using e.minus.low.shift 1

def Small (v : Col) := ∃ i, Col.Peak (Col.flat v) i ∧ Col.Cap (Col.plus v) i ∧
  Col.Cap (Col.minus v) (i-1)

theorem EvenAt.loud (e : EvenAt v j) : ¬Quiet v :=
  fun a => a.excludes e.flat.cap e.low

theorem UpAt.not_small (e : UpAt v j) : ¬Small v := by
  rintro ⟨i,u,h,_⟩
  have := e.flat.unique u
  have := e.up.le h
  omega

theorem Gap.minus_loud (e : Gap v p f) (d : Bool) : ¬Quiet (pivot d (-1) v) := by
  cases d
  · exact e.left.loud
  exact e.minus.loud

theorem Gap.plus_large (e : Gap v p f) (d : Bool) : ¬Small (pivot d 1 v) := by
  cases d
  · exact e.right.not_small
  exact e.plus.not_small
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
