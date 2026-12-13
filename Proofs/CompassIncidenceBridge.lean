import Proofs.CompassIncidenceRecurrence

/-! Two outside powers with an arbitrary intervening vertex word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


open Matrix Seven

def innerStats (m n : ℤ) : Stats := ⟨m+n,m-n,0,0,0⟩

theorem inner_correct {u : F2} (h : u ∈ H) : ∃ m n, Correct u (innerStats m n) := by
  have v := vertex_of_mem h
  obtain ⟨m,n,t,e,f,g,r⟩ := v.data
  refine ⟨m,n,⟨v.base,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [D,slope,t,mom_t,innerStats]; omega
  · simp [D,slope,v.side.1,innerStats]
  · simp [D,slope,v.side.2,innerStats]
  · rw [rowSum,e,g]; simp only [innerStats]; omega
  · rw [rowSum,f,r]; simp only [innerStats]; omega
  · simp [Q,rowSum,v.side.1,v.side.2,innerStats]

def bridge (i j k l m n : ℤ) :=
  combine (combine (entry i k) (innerStats m n)) (entry j l)

theorem bridge_test {u : F2} {m n i j k l : ℤ} (h : Correct u (innerStats m n))
    (ha : accepts (vec (generator i k*u*generator j l))) :
    passes (bridge i j k l m n) :=
  (((correct_gen i k).mul h).mul (correct_gen j l)).test ha

theorem pairing {i j k m n : ℤ} (hk : k ≠ 0) (h : passes (bridge i j k (-k) m n)) :
    j = i ∨ j = 1-i := by
  have e := h.1
  simp only [bridge,combine,entry,innerStats,penalty] at e
  have hi : k * ((j-i)*(j-(1-i))) = 0 := by linear_combination -e
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp hi).resolve_left hk

def obstruction (i m n : ℤ) := 9*(m-n) + 2*(2*i-1)*(m+n)

theorem matched (i k m n : ℤ) :
    (bridge i i k (-k) m n).q = 2*k*penalty i*obstruction i m n := by
  simp only [bridge,combine,entry,innerStats,crossTerm,bias,obstruction]; ring

theorem reflected (i k m n : ℤ) :
    (bridge i (1-i) k (-k) m n).q =
      2*k*penalty i*(obstruction (1-i) m n+(2-11*k)*(2*i-1)) ∧
    (bridge i (1-i) k (-k) m n).b = 2*k*penalty i*(2*i-1) := by
  simp only [bridge,combine,entry,innerStats,crossTerm,bias,obstruction,penalty]
  constructor <;> ring

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
