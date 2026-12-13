import Proofs.CompassGateLoss

/-! A strict loss persists through any number of further syllables. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

def jumpCost (j k : ℤ) := 2*|j|+2*|k|-1
def best (i j k : ℤ) := Crest.flip i j=true ∧ |k|=1

variable {x : F2} {i j k h : ℤ}

theorem last_block (i j k : ℤ) (x : F2) :
    look j (crossGen^j*(axisGen^k*x)) =
      Col.run j.natAbs (pivot (Crest.flip i j) (Crest.power j k) (look i x)) := by
  rw [last_read]
  by_cases a : i<0 <;> by_cases b : j<0 <;>
    simp [Crest.flip,a,b,look,last_axis,Crest.power,change,swap,pivot]

theorem Budget.block (a : Budget (look i x) h) (hj : j≠0) (hk : k≠0) :
    Budget (look j (crossGen^j*(axisGen^k*x))) (h+jumpCost j k) := by
  have t : Crest.power j k≠0 := by unfold Crest.power; split <;> simp [hk]
  rw [last_block i _ _ _,show j.natAbs=j.natAbs-1+1 by omega,Col.run,Function.iterate_succ_apply]
  have e : h+jumpCost j k = h+cost (Crest.power j k)+2*((j.natAbs-1:ℕ):ℤ) := by
    rw [jumpCost,cost,Crest.abs_power,abs_eq_max_neg]; omega
  rw [e]
  exact (a.next _ t).more _

theorem Span.strict (a : Span (look i x) h) (hj : j≠0) (hk : k≠0) (b : ¬best i j k) :
    Budget (look j (crossGen^j*(axisGen^k*x))) (h+jumpCost j k-1) := by
  have t : Crest.power j k≠0 := by unfold Crest.power; split <;> simp [hk]
  have p := a.loss (Crest.flip i j) t (by
    rintro ⟨f,e⟩
    apply b
    refine ⟨f,?_⟩
    rw [← Crest.abs_power j k]
    rcases e with e|e <;> rw [e] <;> decide)
  rw [last_block i _ _ _,show j.natAbs=j.natAbs-1+1 by omega,Col.run,Function.iterate_succ_apply]
  have e : h+jumpCost j k-1 = h+cost (Crest.power j k)-1+2*((j.natAbs-1:ℕ):ℤ) := by
    rw [jumpCost,cost,Crest.abs_power,abs_eq_max_neg]; omega
  rw [e]
  exact p.more _

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
