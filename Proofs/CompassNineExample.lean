import Proofs.CompassNineLifts

/-! A family of odd words passing all the linear tests. -/
namespace Burau4.Compass.Nine
noncomputable section

def tailRuns : Runs :=
  [(true,3),(false,9),(true,2),(false,1),(true,1),(false,1),(true,1),(false,1)]

def sample (k : ℕ) : Runs := (true,5+6*k)::(false,3)::(true,3)::(false,9+6*k)::tailRuns

def core := residues (sample 0)

theorem sample_ext (k : ℕ) : Extends (sample 0) (sample k) :=
  .cons _ 5 k (.cons _ 3 0 (.cons _ 3 0 (.cons _ 9 k (.self _))))

theorem core_test : baseTest core := by
  intro i
  fin_cases i <;> decide +kernel

theorem core_target (i : I) : target i core = 18 * paired i (sample 0) := by
  have he : moment core = (scanMoment core).2.2.2 := by rw [scanMoment_spec]
  rw [target,offset,he]
  fin_cases i <;> decide +kernel


theorem sample_net (k : ℕ) (i : I) : net i (sample k) = net i (sample 0) := by
  let r (n : ℕ) := (false,3)::(true,3)::(false,9+6*n)::tailRuns
  have hh : Extends (r 0) (r k) := .cons _ 3 0 (.cons _ 3 0 (.cons _ 9 k (.self _)))
  have ht : contribution (finish i (residues (r 0))) true +
      contribution (finish i (residues tailRuns)) false = 0 := by
    fin_cases i <;> decide +kernel
  have hu : net i (r k) = net i (r 0) +
      contribution (finish i (residues tailRuns)) false * k := by
    simp only [r,net,show (9+6*k)/6 = 1+k by omega,show (9+0)/6 = 1 by decide,
      show (3:ℕ)/6 = 0 by decide,Nat.cast_zero,mul_zero,zero_add,Nat.cast_add,mul_add]
    rw [add_right_comm]
  change net i ((true,5+6*k)::r k) = net i ((true,5+6*0)::r 0)
  rw [net,hh.fixed,hu,show (5+6*k)/6 = k by omega]
  conv_rhs => rw [net]
  have hv := congrArg (· * (k : ℤ)) ht
  rw [add_mul,zero_mul] at hv
  simp only [show (5+0)/6 = 0 by decide,Nat.cast_zero,mul_zero,zero_add]
  rw [add_left_comm,hv,add_zero]

theorem sample_linear (k : ℕ) : linearTest (sample k) := by
  rw [linearTest,(sample_ext k).fixed]
  refine ⟨core_test,fun i => ?_⟩
  rw [paired,(sample_ext k).fixed,sample_net k,sample_net k]
  exact (core_target i).symm

theorem sample_size (k : ℕ) : (writeRuns (sample k)).length = 39 + 12*k := by
  simp only [sample,write_cons,List.length_append,List.length_replicate,
    show (writeRuns tailRuns).length = 19 by decide]
  omega

end
end Burau4.Compass.Nine
