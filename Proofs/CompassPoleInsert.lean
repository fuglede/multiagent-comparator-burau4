import Proofs.CompassPoleHole

/-! At most ten label and exponent pairs per interior position, with no bound on either integer. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def indexList (p : ℤ) (s t : Data) :=
  [2*oddCenter s t,2*oddCenter s t+1] ++
    twoRoots p ((mixedQ s t - mixedP s t)*t.e) s.c ++
    twoRoots p ((mixedQ s t + mixedP s t)*t.e) s.c

def insertions (v w : Walk) : List (ℤ × ℤ) :=
  let p := -((accumulate v).p+(accumulate w).p)
  liftIndices p (indexList p (collectData v) (collectData w))

theorem two_len (p a x : ℤ) : (twoRoots p a x).length ≤ 4 := by
  rw [twoRoots,List.length_append]
  have := roots_length p a (2*x)
  have := roots_length p (-a) (2*x-1)
  omega

theorem insertion_count (v w : Walk) : (insertions v w).length ≤ 10 := by
  have he (p : ℤ) (s t : Data) : (indexList p s t).length ≤ 10 := by
    rw [indexList,List.length_append,List.length_append,List.length_cons,List.length_cons,
      List.length_nil]
    have := two_len p ((mixedQ s t - mixedP s t)*t.e) s.c
    have := two_len p ((mixedQ s t + mixedP s t)*t.e) s.c
    omega
  simp only [insertions,liftIndices,List.length_map]
  exact he _ _ _

theorem insertion_mem {v w : Walk} {i k : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (h : accepts (vec (Y v * generator i k * Y w))) : (i,k) ∈ insertions v w := by
  let p := -((accumulate v).p+(accumulate w).p)
  have hp : k*penalty i = p := by
    have e := ((((correct_word v).mul (correct_gen i k)).mul (correct_word w)).test h).1
    simp only [combine,entry] at e
    unfold p; omega
  have a := (((reads_word v).mul (reads_gen i k)).mul (reads_word w)).check h
  apply lift_mem hi ho hp
  rw [indexList,List.mem_append,List.mem_append]
  rcases signs k with e|e
  · rcases even_hole (data_sign w) e a with b|b
    · exact .inl (.inr (roots_rate hk hp b))
    · exact .inr (roots_rate hk hp b)
  · have := odd_hole (data_sign w) e a
    left; left; simp; omega

theorem insertions_exact (v w : Walk) :
    (∃ i k : ℤ, i ≠ 0 ∧ i ≠ 1 ∧ k ≠ 0 ∧ accepts (vec (Y v*generator i k*Y w))) ↔
    ∃ c ∈ insertions v w, c.1 ≠ 0 ∧ c.1 ≠ 1 ∧ c.2 ≠ 0 ∧
      accepts (vec (Y v*generator c.1 c.2*Y w)) := by
  constructor
  · rintro ⟨i,k,hi,ho,hk,h⟩
    exact ⟨(i,k),insertion_mem hi ho hk h,hi,ho,hk,h⟩
  · rintro ⟨⟨i,k⟩,_,hi,ho,hk,h⟩
    exact ⟨i,k,hi,ho,hk,h⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
