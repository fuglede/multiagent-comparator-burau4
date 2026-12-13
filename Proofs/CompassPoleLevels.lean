import Proofs.CompassPoleAlternatives

/-! Only equal or neighboring distances from the two vertex levels can match. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def key (i : ℤ) := 2*(i/2)*(1-2*(i%2))-1

theorem key_eq (i : ℤ) : key i = if i%2=0 then i-1 else -i := by
  unfold key
  split
  next h => rw [h]; omega
  next h => rw [show i%2=1 by omega]; omega

theorem convert_penalty (i k : ℤ) : k*penalty i = 2*(i/2)*rate i k*key i := by
  rw [key_eq,rate,penalty]
  split
  next h =>
    rw [h]
    have hi : i = 2*(i/2) := by omega
    linear_combination k*(i-1)*hi
  next h =>
    rw [show i%2=1 by omega]
    have hi : i-1 = 2*(i/2) := by omega
    linear_combination k*i*hi

theorem even_key {i j k l e : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (h : k*penalty i+l*penalty j = 0)
    (a : (i/2)*rate i k*e + (j/2)*rate j l = 0) : key i = e*key j := by
  have hn : k*penalty i ≠ 0 := mul_ne_zero hk (mul_ne_zero hi (sub_ne_zero.mpr ho))
  rw [convert_penalty] at hn
  rw [convert_penalty,convert_penalty] at h
  apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
  linear_combination h - 2*key j*a

def depth (i : ℤ) := max (-i) (i-1)

theorem neighbors {i j k l e M b : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (he : e=1 ∨ e= -1) (h : k*penalty i+l*penalty j = 0)
    (a : Together (i/2) (i%2) (j/2) (j%2) k l (rate i k) (rate j l) e M b) :
    |depth i-depth j| ≤ 1 := by
  rw [depth,depth,abs_eq_max_neg]
  rcases a with ⟨_,_,a⟩|⟨_,_,a,_⟩
  · have u := even_key hi ho hk h a
    simp only [key_eq] at u
    rcases he with rfl|rfl <;> split_ifs at u <;> omega
  · rcases he with rfl|rfl <;> omega

theorem middle {i j k l : ℤ} {u : F2} (hi : i ≠ 0) (ho : i ≠ 1) (hj : j ≠ 0) (hu : j ≠ 1)
    (hm : u ∈ H) (h : accepts (vec (generator i k*u*generator j l))) :
    k*penalty i+l*penalty j = 0 ∧ ∃ M b : ℤ, X u 0 0 = T (-M) ∧
      Together (i/2) (i%2) (j/2) (j%2) k l (rate i k) (rate j l) (parity M) M b := by
  obtain ⟨_,_,v⟩ := inner_correct hm
  obtain ⟨M,b,e,t⟩ := vertex_data hm
  refine ⟨?_,M,b,e,?_⟩
  · simpa only [bridge,combine,entry,innerStats,add_zero] using (bridge_test v h).1
  · exact options (by omega) (by omega) (signs M) ((((reads_gen i k).mul t).mul (reads_gen j l)).check h)

theorem adjacent_depths {i j k l : ℤ} {u : F2} (hi : i ≠ 0) (ho : i ≠ 1) (hj : j ≠ 0)
    (hu : j ≠ 1) (hk : k ≠ 0) (hm : u ∈ H)
    (h : accepts (vec (generator i k*u*generator j l))) : |depth i-depth j| ≤ 1 := by
  obtain ⟨p,M,b,_,a⟩ := middle hi ho hj hu hm h
  exact neighbors hi ho hk (signs M) p a

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
