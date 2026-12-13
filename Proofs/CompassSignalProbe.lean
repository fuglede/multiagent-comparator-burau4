import Proofs.CompassSignalTest

/-! Probe the fixed vector (2,2,-1) through the second moment. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

theorem second_mul (x y : R) :
    mom 2 (x*y) = mom 2 x * mom 0 y + 2 * mom 1 x * mom 1 y + mom 0 x * mom 2 y := by
  induction x using LaurentPolynomial.induction_on' with
  | add x z h k => rw [add_mul,map_add,map_add,map_add,map_add,h,k]; ring
  | C_mul_T n a =>
    induction y using LaurentPolynomial.induction_on' with
    | add x z h k => rw [mul_add,map_add,map_add,map_add,map_add,h,k]; ring
    | C_mul_T m b =>
      have sc (i j : ℤ) : LaurentPolynomial.C i * T j = i • (T j : R) := by
        simp [zsmul_eq_mul]
      simp only [sc,smul_mul_assoc,mul_smul_comm,← T_add,map_zsmul,mom_t]
      simp only [zsmul_eq_mul]
      ring

def probe (X : M) (j : Fin 3) : R := X j 0 + X j 0 + (X j 1 + X j 1) - X j 2
def read (n : ℕ) (X : M) (j : Fin 3) := mom n (probe X j)

theorem probe_forward (i : ℤ) (X : M) :
    probe (forward i * X) 0 = probe X 1 ∧
    probe (forward i * X) 1 = -P * probe X 0 + J*T i * probe X 2 ∧
    probe (forward i * X) 2 = T (-i) * probe X 0 + P * probe X 2 := by
  obtain ⟨a,b,c,_⟩ := rows i X
  simp only [probe,a,b,c]
  exact ⟨trivial,by ring,by ring⟩

theorem massP : mom 0 P = 3 := by simpa using m0p1 0
theorem slopeP : mom 1 P = 0 := by simpa using m1p1 0
theorem bendP : mom 2 P = 2 := by simpa using m2p1 0

def Low (X : M) (s : Counts) : Prop :=
  read 0 X 0 = 2 ∧ read 0 X 1 = 2 ∧ read 0 X 2 = -1 ∧
  read 1 X 0 = 8*s.b ∧ read 1 X 1 = 8*s.a+8*s.b ∧ read 1 X 2 = -2*s.a-4*s.b

theorem low_iff (i : ℤ) (X : M) (s : Counts) :
    Low (forward i * X) (up i s) ↔ Low X s := by
  obtain ⟨a,b,c⟩ := probe_forward i X
  simp only [Low,read,a,b,c,map_add,(moments_mul _ _).1,(moments_mul _ _).2,
    map_neg,massP,slopeP,J,map_sub,m_zero,m_one,mom_t,pow_zero,pow_one,up,mul_zero,zero_mul,zero_add,add_zero,one_mul,mul_one]
  constructor <;> intro h <;>
    have he : mom 0 (probe X 0) = 2 ∧ mom 0 (probe X 2) = -1 := by omega
  all_goals simp only [he.1,he.2,eq_self,true_and] at h ⊢
  all_goals omega

theorem low_run (w : Walk) : Low (run w) (count w) := by
  induction w with
  | nil => simp [run,count,start,Low,read,probe,m_zero,m_one]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · apply (low_iff i _ _).mp
      rwa [undo,count,up_down]
    · rw [run,count,low_iff]; exact ih

end
end Burau4.Compass.Signal
