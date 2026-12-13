import Proofs.CompassNineExact

/-! The finite phase only depends on the run residues.
For candidates passing the moment identity, so does the desired phase. -/
namespace Burau4.Compass.Nine
open Polynomial
noncomputable section

theorem phase_append (i : I) (l r : List Bool) :
    mulPhase i (l++r) = mulPhase i r * mulPhase (finish i r) l := by
  induction l with
  | nil => simp [mulPhase]
  | cons d l ih =>
    rw [List.cons_append,mulPhase,(scan_append _ _ _).1,ih,mulPhase,mul_assoc]

theorem phase_six (i : I) (d : Bool) : mulPhase i (List.replicate 6 d) = 1 := by
  cases d <;> fin_cases i <;> decide

theorem phase_many (i : I) (d : Bool) (k : ℕ) :
    mulPhase i (List.replicate (6*k) d) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,← List.replicate_append_replicate,phase_append,
      (six i d).1,ih,phase_six,mul_one]

theorem phase_residue (i : I) (l : Runs) :
    mulPhase i (writeRuns l) = mulPhase i (residues l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have he : List.replicate p.2 p.1 =
        List.replicate (6*(p.2/6)) p.1 ++ List.replicate (p.2%6) p.1 := by
      rw [List.replicate_append_replicate,Nat.div_add_mod]
    rw [write_cons,show residues (p::l) = List.replicate (p.2%6) p.1 ++ residues l from rfl,he]
    simp only [phase_append,phase_many,mul_one,ih,(decompose _ _).1]

theorem mod_six (l : Runs) (d : Bool) :
    (writeRuns l).count d % 6 = (residues l).count d % 6 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [write_cons,show residues (p::l) = List.replicate (p.2%6) p.1 ++ residues l from rfl]
    simp only [List.count_append,List.count_replicate]
    split <;> omega

def want (r : List Bool) : K := z ^ ((2*((scanMoment r).2.2.2-1)) % 3).toNat

theorem phase_goal {l : Runs} (hm : moment (writeRuns l) = (high (writeRuns l) : ℤ)+1) :
    ev (X^(high (writeRuns l)*2)) = want (residues l) := by
  have he : offset (writeRuns l) = offset (residues l) := offset_residues l []
  unfold offset at he
  have := mod_six l false
  have hv : ∀ n : ℕ, z^n = z^(n%3) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add,pow_mul,show z^3 = 1 by decide,one_pow,one_mul]
  rw [map_pow,ev_X,hv,want,scanMoment_spec]
  dsimp only
  congr 1
  omega

end
end Burau4.Compass.Nine
