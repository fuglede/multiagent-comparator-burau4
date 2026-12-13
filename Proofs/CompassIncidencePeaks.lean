import Proofs.CompassIncidenceReflection

/-! One-sided degree estimates, including zero entries. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col
open ReflectionSupport

def Peak (f : R) (h : ℤ) := f.degree = (h : WithBot ℤ)
def Cap (f : R) (h : ℤ) := f.degree ≤ (h : WithBot ℤ)

variable {f g : R} {h i j : ℤ}

theorem peak_T (i : ℤ) : Peak (T i) i := degree_T _
theorem peak_one : Peak 1 0 := ends_one.hi
theorem cap_zero (i : ℤ) : Cap 0 i := by simp [Cap]
theorem Peak.cap (e : Peak f h) : Cap f h := le_of_eq e
theorem Peak.unique (e : Peak f h) (a : Peak f i) : h = i := WithBot.coe_injective (e.symm.trans a)
theorem Peak.ne (e : Peak f h) : f ≠ 0 := by intro hf; simp [Peak,hf] at e
theorem Peak.high_eq (e : Peak f h) : high f = h := by simp [high,show f.degree=_ from e]
theorem Peak.le (e : Peak f h) (a : Cap f i) : h ≤ i :=
  WithBot.coe_le_coe.mp (le_trans (le_of_eq e.symm) a)

theorem Cap.mono (a : Cap f h) (hh : h ≤ i) : Cap f i :=
  le_trans a (WithBot.coe_le_coe.mpr hh)
theorem Cap.add (a : Cap f h) (b : Cap g i) (ha : h ≤ j) (hb : i ≤ j) : Cap (f+g) j :=
  le_trans (degree_add_le _ _) (max_le (a.mono ha) (b.mono hb))

theorem Peak.mul (e : Peak f h) (a : Peak g i) : Peak (f*g) (h+i) := by
  unfold Peak at *
  rw [degree_mul,e,a,WithBot.coe_add]

theorem Cap.mul (a : Cap f h) (b : Cap g i) : Cap (f*g) (h+i) := by
  unfold Cap at *
  rw [degree_mul,WithBot.coe_add]
  exact add_le_add a b

theorem Peak.neg (e : Peak f h) : Peak (-f) h := by
  unfold Peak
  rw [degree_eq,AddMonoidAlgebra.supDegree_neg,← degree_eq]; exact e
theorem Cap.neg (a : Cap f h) : Cap (-f) h := by
  unfold Cap
  rw [degree_eq,AddMonoidAlgebra.supDegree_neg,← degree_eq]; exact a

theorem Peak.add (e : Peak f h) (b : Cap g i) (hi : i < h) : Peak (f+g) h := by
  have he : g.degree < f.degree :=
    lt_of_le_of_lt b (by rwa [show f.degree=_ from e,WithBot.coe_lt_coe])
  simp only [Peak,degree_eq] at he e ⊢
  exact (AddMonoidAlgebra.supDegree_add_eq_left he).trans e

theorem Peak.after (e : Peak f h) (b : Cap g i) (hi : i < h) : Peak (g+f) h :=
  add_comm f g ▸ e.add b hi

theorem Peak.shift (e : Peak f h) (i : ℤ) : Peak (T i*f) (i+h) := (peak_T i).mul e
theorem Cap.shift (a : Cap f h) (i : ℤ) : Cap (T i*f) (i+h) := (peak_T i).cap.mul a

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
