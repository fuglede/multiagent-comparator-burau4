import Proofs.CompassMiddleCosets

/-! A sign change costs at least two in the lag-one correlation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {f : R}

def mixed (f : R) := (∃ i : ℤ, f.coeff i<0) ∧ (∃ j : ℤ, 0 < f.coeff j)

theorem mixed_of_energy (a : mom 0 f=1) (b : (sq f).coeff 0=3) : mixed f := by
  rw [aug_sum] at a
  constructor
  · by_contra! h
    have := Finset.card_pos.mpr (show f.coeff.support.Nonempty from by
      by_contra! z; simp [z] at a)
    have c : (f.coeff.support.card : ℤ) ≤ 1 := by
      calc
        _ = ∑ _ ∈ f.coeff.support, (1:ℤ) := by simp
        _ ≤ _ := by
          rw [← a]
          apply Finset.sum_le_sum
          intro i hi
          have := Finsupp.mem_support_iff.mp hi
          specialize h i
          omega
    obtain ⟨i,u⟩ := Finset.card_eq_one.mp (show f.coeff.support.card=1 by omega)
    rw [sq,EdgePlane.norm_constant,u,Finset.sum_singleton] at b
    rw [u,Finset.sum_singleton] at a
    simp [a] at b
  by_contra! h
  have t := Finset.sum_nonpos (s:=f.coeff.support) (fun i _ => h i)
  omega

theorem mixed.energy (e : mixed f) : mom 0 f + 2 ≤ (sq f).coeff 0 := by
  obtain ⟨⟨i,h⟩,_⟩ := e
  have c : f.coeff i ^ 2-f.coeff i ≤
      ∑ j ∈ f.coeff.support, (f.coeff j ^ 2-f.coeff j) := by
    apply Finset.single_le_sum _ (Finsupp.mem_support_iff.mpr h.ne)
    intro k _
    rw [pow_two]
    exact sub_nonneg.mpr (int_square _)
  rw [Finset.sum_sub_distrib,← aug_sum,← EdgePlane.norm_constant] at c
  change _ ≤ (f*invert f).coeff 0
  nlinarith [sq_pos_of_ne_zero h.ne]

theorem lag_formula (f : R) :
    (sq (f-T 1*f)).coeff 0 = 2*((sq f).coeff 0-(sq f).coeff 1) := by
  have t : sq (f-T 1*f)=sq f+sq f-Resolve.weight*sq f := by
    rw [sq,map_sub,map_mul,invert_T,Resolve.weight,sq]
    linear_combination f*invert f*Col.unit_T
  have s : (sq f).coeff (-1)=(sq f).coeff 1 := (symmetric f (-1)).symm
  rw [t,Resolve.weight,add_mul]
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply,Finsupp.sub_apply,shift_coeff,zero_sub,neg_neg,s]
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
