import Proofs.CompassNineSign

/-! Compute the value and derivative at minus one over the integers. -/
namespace Burau4.Compass.Nine
open Polynomial
noncomputable section

def slopeStep (d : Bool) : ZM :=
  if d then !![-1,-1,-1;1,0,0;0,0,0] else !![-1,0,-1;0,0,1;0,0,0]

def signScan : List Bool → ZM × ZM
  | [] => (1,0)
  | d::w =>
    let t := signScan w
    (step (-1) d * t.1,slopeStep d * t.1 + step (-1) d * t.2)

theorem signScan_eq (w : List Bool) :
    signScan w = (mark (pencil w),slopeM (pencil w)) := by
  induction w with
  | nil =>
    have he : slopeM 1 = 0 := by
      apply Matrix.ext; intro i j
      by_cases hh : i = j <;> simp [slopeM,slope,hh]
    simp [signScan,pencil,he]
  | cons d w ih =>
    have he : slopeM (step X d) = slopeStep d := by
      apply Matrix.ext; intro i j
      cases d <;> fin_cases i <;> fin_cases j <;> norm_num [slopeM,slope,step,slopeStep]
    rw [signScan,ih,pencil_cons,slopeM_mul,map_mul,mark_step,he]

theorem sign_scalar (a : ℕ) :
    mark (scalar (a*2)) = 1 ∧ slopeM (scalar (a*2)) = (-(a*2 : ℤ)) • (1 : ZM) := by
  constructor <;> apply Matrix.ext <;> intro i j <;> by_cases hh : i = j
  · subst j; simp [mark,scalar,pow_mul,mul_comm a 2]
  · simp [mark,scalar,hh]
  · subst j; simp [slopeM,scalar,Ray.slope_power]
  · simp [slopeM,scalar,hh,slope]

theorem signed_sample_small (k : ℕ) (hk : k = 0 ∨ k = 1) :
    same (pencil (writeRuns (sample k)) ^ 2) (scalar ((18+6*k)*2)) := by
  let w := writeRuns (sample k)
  have he : signScan (w++w) = (1,(-((18+6*k : ℤ)*2)) • (1 : ZM)) := by
    rcases hk with rfl|rfl <;> decide +kernel
  rw [signScan_eq,pencil_append,← pow_two] at he
  rw [same,(sign_scalar _).1,(sign_scalar _).2]
  push_cast
  exact Prod.mk.inj he

end
end Burau4.Compass.Nine
