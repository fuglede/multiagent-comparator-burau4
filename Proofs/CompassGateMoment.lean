import Proofs.CompassGatePattern

/-! The first moment is a signed cubic. On three levels the second moment counts ordered pairs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def cubic (j : ℤ) := j*(j-1)*(j+1)

theorem slope10 (w : Walk) : D (Y w) 1 0 = 4*signed cubic w := by
  induction w with
  | nil => rw [show Y []=1 from map_one exchange,D_one]; rfl
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    rw [Y_cons,D_mul,word_base,gen_value,one_mul,mul_one,Matrix.add_apply,ih,
      (first_gen i (sign d)).mid]
    cases d <;> simp [signed_pos,signed_neg,sign,entry,bias,penalty,cubic] <;> ring

def minus : Walk → ℤ
  | [] => 0
  | (i,d)::w => (if i= -1 then sign d else 0)+minus w

def pairs : Walk → ℤ
  | [] => 0
  | (i,d)::w => (if i=1 then sign d*minus w else 0)+pairs w

theorem central_gen {i : ℤ} (h : i= -1 ∨ i=0 ∨ i=1) (k : ℤ) :
    D (generator i k) 1 0=0 ∧ Q (generator i k) 1 0=0 ∧
    D (generator i k) 1 2= -12*(if i=1 then k else 0) ∧
    D (generator i k) 2 0= -6*(if i= -1 then k else 0) := by
  have t : D (generator i k) = powerB (-i) * J0 k * powerB i := gen_slope i k
  rw [gen_Q,t,crossing_matrix,crossing_matrix]
  rcases h with rfl|rfl|rfl <;>
    simp [J0,lastCoord,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct] <;> ring

theorem central_moments {w : Walk} (h : Three w) :
    D (Y w) 1 0=0 ∧ D (Y w) 2 0= -6*minus w ∧ Q (Y w) 1 0=144*pairs w := by
  induction w with
  | nil => simp [show Y []=1 from map_one exchange,D_one,Q,X_one,minus,pairs]
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    have e : -1 ≤ i ∧ i ≤ 1 := h (i,d) (by simp)
    obtain ⟨a,b,c⟩ := ih (fun q m => h q (List.mem_cons_of_mem _ m))
    obtain ⟨y,z,u,v⟩ := central_gen (i:=i) (by omega) (sign d)
    rw [Y_cons,D_mul,Q_mul,gen_value,word_base,one_mul,mul_one,one_mul,mul_one,two_smul]
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_three,y,z,u,v,a,b,c,minus,pairs]
    split_ifs <;> simp <;> (try constructor) <;> ring

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
