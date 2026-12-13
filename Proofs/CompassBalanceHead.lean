import Proofs.CompassBalanceBoth

/-! Both Laurent ends are controlled when the leading power is replaced by any nonzero power. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate

def frontCol (i k : ℤ) (x : F2) := look k (exchange (crossGen^i*x))

variable {i j k l : ℤ} {x : F2}

theorem first_col (i k : ℤ) :
    frontCol i k (generator i k) = Col.run k.natAbs origin := by
  rw [frontCol,generator,← mul_assoc,← mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,one_mul,
    map_mul,map_zpow,map_zpow,exchange_a,exchange_b,last_read]
  have e : look k (axisGen^i) = origin := by
    unfold look
    split <;> simp [tailCol,axis_matrix,diagonalStep,origin,Col.swap]
  rw [e]

theorem more_col (i j k l : ℤ) (x : F2) :
    frontCol i k (generator i k*x) = Col.run k.natAbs
      (pivot (Crest.flip l k) (power k (i-j)) (frontCol j l x)) := by
  have e : crossGen^i*(generator i k*x) = axisGen^k * (crossGen^(i-j)*(crossGen^j*x)) := by
    simp only [generator,sub_eq_add_neg,zpow_add,zpow_neg]
    group
  rw [frontCol,e,map_mul,map_mul,map_zpow,map_zpow,exchange_a,exchange_b,read_last l,frontCol]

theorem first_pair (i : ℤ) (t : k≠0) : Paired (frontCol i k (generator i k)) := by
  obtain ⟨_,_,u,v,_⟩ := Span.start (by omega : 0<k.natAbs)
  rw [first_col]
  exact paired_of_state u v

theorem jump_size (k : ℤ) (s : 3 ∣ i-j) (e : i≠j) :
    3≤|power k (i-j)| ∧ 3 ∣ power k (i-j) := by
  rw [abs_power,abs_eq_max_neg]; unfold power; split <;> omega

theorem Lattice.pair (a : Lattice i k x) :
    Paired (frontCol i k x) ∧ Island k.natAbs (frontCol i k x).dual := by
  induction a with
  | @start i k t =>
    refine ⟨first_pair i t,?_⟩
    rw [first_col,dual_run]
    exact start_dual (by omega)
  | @more i j k l x a s n t h ih =>
    rw [more_col i j k l,dual_run,dual_pivot]
    obtain ⟨b,c⟩ := jump_size k s n
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at h
    exact ⟨ih.1.run a.front.any ih.2.any b c _ (by omega),
      ih.2.advance (by rwa [abs_neg]) (dvd_neg.mpr c) _ (by omega) (by omega)⟩

theorem Lattice.extra (a : Lattice j l x) (s : 3 ∣ i-j) (e : i≠j) (t : k≠0) :
    Paired (frontCol i k (generator i k*x)) := by
  rw [more_col i j k l]
  obtain ⟨b,c⟩ := jump_size k s e
  exact a.pair.1.run a.front.any a.pair.2.any b c _ (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
