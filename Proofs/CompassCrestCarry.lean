import Proofs.CompassCrestEnds

/-! Carry one signed integer. Positive and negative values constrain opposite Laurent ends. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

structure Carry (v : Col) (p : ℤ) : Prop where
  high : Limit v p
  low : Limit v.dual (-p)

def Safe (d : Bool) (n : ℕ) (p k : ℤ) := Pass d n p k ∧ Pass d n (-p) (-k)

theorem limit_neg (d : Bool) (n : ℕ) {k : ℤ} (h : Size d k) :
    limit d n (-k) = -limit d n k := by
  have := h.1
  rw [abs_eq_max_neg] at this
  unfold limit
  split_ifs <;> omega

variable {v : Col} {k p : ℤ} {n : ℕ} {d : Bool}

theorem Carry.advance (c : Carry v p) (h : Size d k) (e : Safe d n p k) (hn : 2 ≤ n) :
    Carry (Col.run n (pivot d k v)) (limit d n k) := by
  refine ⟨c.high.block h hn e.1,?_⟩
  rw [dual_run,dual_pivot,← limit_neg d n h]
  exact c.low.block h.neg hn e.2

theorem Carry.reject (c : Carry v p) (h : Size d k) (hn : 0 < n) :
    ¬ Reach (Col.run n (pivot d k v)).pair :=
  Crest.reject c.high.good c.low.good h hn

theorem Carry.start (hn : 0 < n) : Carry (Col.run n Col.seed) 0 := by
  refine ⟨(Crest.start hn).limitOf _,?_⟩
  rw [dual_run,show Col.dual Col.seed = Col.seed by simp [Col.seed,Col.dual]]
  exact (Crest.start hn).limitOf _

theorem Safe.of_le (h : p=0 ∨ |k| ≤ |p|) : Safe d n p k := by
  simp only [abs_eq_max_neg] at h
  unfold Safe Pass
  constructor <;> intros <;> omega

theorem Safe.free (h : d=false ∨ 2 < n) : Safe d n p k := by
  unfold Safe Pass
  constructor <;> intros <;> simp_all

theorem limit_bound (d : Bool) (n : ℕ) (k : ℤ) :
    limit d n k=0 ∨ |k| ≤ |limit d n k| := by
  simp only [limit,abs_eq_max_neg]
  split_ifs <;> omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
