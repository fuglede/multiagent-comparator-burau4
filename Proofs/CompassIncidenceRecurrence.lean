import Proofs.CompassIncidencePowers

/-! A test using only integer arithmetic, with no Laurent polynomial multiplication. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


open Matrix Seven

theorem correct_gen (j k : ℤ) : Correct (generator j k) (entry j k) := by
  have h := first_gen j k
  refine ⟨h,?_⟩
  have add (A B : Mat) : rowSum (A+B) 0 = rowSum A 0 + rowSum B 0 := by
    simp only [rowSum,Matrix.add_apply]; omega
  have sub (A : Mat) : rowSum (lastCoord*A - A*lastCoord) 0 = A 2 0 := by
    simp [rowSum,lastCoord,Matrix.mul_apply,Fin.sum_univ_three]
  rw [gen_Q,add,h.cross h,sub,h.bot]
  simp only [crossTerm,entry,bias,penalty]
  ring

def emptyStats : Stats := ⟨0,0,0,0,0⟩

theorem correct_one : Correct 1 emptyStats := by
  constructor
  · constructor <;> simp [V_one,D_one,rowSum,emptyStats]
  · simp [Q,rowSum,X_one,emptyStats]

def accumulate : Walk → Stats
  | [] => emptyStats
  | (j,d)::w => combine (entry j (sign d)) (accumulate w)

theorem correct_word (w : Walk) : Correct (Y w) (accumulate w) := by
  induction w with
  | nil => rw [show Y []=1 from map_one exchange]; exact correct_one
  | cons p w ih =>
    obtain ⟨j,d⟩ := p
    rw [Y_cons,accumulate]
    exact (correct_gen _ _).mul ih

def passes (s : Stats) : Prop := s.p = 0 ∧ 4*s.b ∣ s.q

theorem Correct.test {x : F2} {s : Stats} (h : Correct x s) (ha : accepts (vec x)) :
    passes s := by
  obtain ⟨k,e⟩ : ∃ k, Local (vec x) k := by
    by_cases hn : vec x = 0
    · exact ⟨0,local_line (by rw [hn]; rfl)⟩
    obtain ⟨k,e,_⟩ := ((accepts_iff _).mp ha).bound hn
    exact ⟨k,e⟩
  have hz : mom 0 (X x 1 0) = 0 := congrArg (fun A : Mat => A 1 0) h.unit
  have he := e.first
  have hq := e.second hz
  rw [vec,map_add,hz,mul_zero] at he
  change D x 1 0 + D x 2 0 = 0 at he
  rw [h.mid,h.bot] at he
  have hp : s.p = 0 := by omega
  rw [vec,map_add] at hq
  change rowSum (Q x) 0 = 2*k*D x 1 0 at hq
  rw [h.quad,h.mid,hp] at hq
  exact ⟨hp,-k,by rw [hq]; ring⟩

theorem arithmetic_test {w : Walk} (h : accepts (vec (Y w))) : passes (accumulate w) :=
  (correct_word w).test h

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
