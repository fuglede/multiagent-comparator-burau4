import Proofs.CompassIncidenceColumn

/-! A single expression for the transverse pair in both orders of the reflected labels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col

def stage (n : ℕ) (k : ℤ) := run (2*n+1) (change k (run n seed))
def finish (n : ℕ) (k : ℤ) := run n (change k (stage n k))

theorem first_run (n : ℕ) : ofWord (crossGen^((n:ℤ)+1)) = run n seed := by
  rw [zpow_add_one,forward,← start_step,← pos,mul_one]

theorem rev_run (n : ℕ) : swap (ofWord (crossGen^(-(n:ℤ)))) = run n seed := by
  simpa only [mul_one,start] using backward n 1

theorem reflected_left (n : ℕ) (k : ℤ) :
    vec (generator (-(n:ℤ)) k * generator (1-(-(n:ℤ))) (-k)) = (finish n k).pair := by
  have he : ofWord (generator (-(n:ℤ)) k * generator (1-(-(n:ℤ))) (-k)) =
      finish n k := by
    simp only [generator,neg_neg,mul_assoc]
    rw [← mul_assoc (crossGen^(-(n:ℤ))),← zpow_add,
      show -(n:ℤ)+ -(1-(-(n:ℤ))) = -((↑(2*n+1:ℕ)):ℤ) by push_cast; ring,
      show 1-(-(n:ℤ)) = n+1 by omega,forward,axis,backward,flip_axis,neg_neg,first_run]
    rfl
  exact congrArg pair he

theorem reflected_right (n : ℕ) (k : ℤ) :
    vec (generator ((n:ℤ)+1) k * generator (1-((n:ℤ)+1)) (-k)) =
      mirror (finish n (-k)).pair := by
  have he : swap (ofWord (generator ((n:ℤ)+1) k * generator (1-((n:ℤ)+1)) (-k))) =
      step (finish n (-k)) := by
    rw [show 1-((n:ℤ)+1) = -n by omega]
    simp only [generator,neg_neg,mul_assoc]
    rw [← mul_assoc (crossGen^((n:ℤ)+1)),← zpow_add,
      show (n:ℤ)+1+n = (↑(2*n+1:ℕ):ℤ) by push_cast; ring,
      ← Nat.cast_succ,backward,flip_axis,forward,axis,rev_run,run_succ]
    rfl
  exact congrArg (fun v => v.swap.pair) he

def dual (v : Col) : Col := ⟨invert v.x,invert v.y,T 1*invert v.c⟩

theorem dual_step (v : Col) : dual (step v) = step (dual v) := by
  have hb : invert (B 0) = B 0*T 1 := by
    simp only [B,bar_S,map_mul,map_add,map_one,invert_T,neg_neg,T_zero,one_mul]
    rw [mul_assoc,add_mul,one_mul,← T_add,neg_add_cancel,T_zero,add_comm]
  have hc : T 1*invert (C' 0) = C' 0 := by
    simp only [C',neg_zero,T_zero,mul_one,map_add,map_one,invert_T]
    rw [mul_add,mul_one,← T_add,add_neg_cancel,T_zero,add_comm]
  simp only [step,pair,mirror,dual,map_add,map_mul,map_neg,bar_P,hb,mul_assoc,mul_add,
    ← mul_assoc (T 1) (invert _),hc]
  congr 1
  ring

theorem dual_run (n : ℕ) (v : Col) : dual (run n v) = run n (dual v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ,dual_step,ih,run_succ]

theorem dual_finish (n : ℕ) (k : ℤ) : dual (finish n k) = finish n (-k) := by
  have hc (v : Col) : dual (change k v) = change (-k) (dual v) := by
    simp [dual,change]
  rw [finish,stage,dual_run,hc,dual_run,hc,dual_run,show dual seed = seed by simp [seed,dual]]
  rfl

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
