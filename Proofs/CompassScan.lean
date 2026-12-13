import Proofs.CompassMoment

/-! A right-to-left computation of the moment using four integers. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def coord (r : List Bool) (i : Fin 3) : ℤ :=
  (-1)^r.length * eval 1 ((pencil r * projector) i 0)

private theorem link_row (r : List Bool) :
    link r = (pencil r * projector) 0 0 + (pencil r * projector) 1 0 +
      X * (pencil r * projector) 2 0 := by
  change (projector * pencil r * projector) 0 0 = _
  rw [mul_assoc, Matrix.mul_apply]
  simp [Fin.sum_univ_three,projector]

theorem coord_sum (r : List Bool) : coord r 0 + coord r 1 + coord r 2 = 1 := by
  have he := link_one r
  rw [link_row,eval_add,eval_add,eval_mul,eval_X,one_mul] at he
  unfold coord
  rw [← mul_add,← mul_add,he,← pow_two,← pow_mul,Nat.mul_comm,pow_mul]
  simp

theorem link_q (r : List Bool) :
    link (false::r) = -link r + (X-1) * (pencil r * projector) 2 0 := by
  rw [link_row,link_row,pencil_cons,mul_assoc]
  generalize pencil r * projector = A
  simp [Matrix.mul_apply,Fin.sum_univ_three,step]
  ring

theorem moment_p (r : List Bool) : moment (true::r) = moment r := by
  simp [moment,link,bridge_left,pow_succ]

theorem moment_q (r : List Bool) : moment (false::r) = moment r - coord r 2 := by
  simp [moment,link_q,pow_succ,derivative_mul,coord]
  ring

theorem coord_p (r : List Bool) :
    (coord (true::r) 0,coord (true::r) 1,coord (true::r) 2) =
      (2-coord r 2,-coord r 0,-coord r 1) := by
  have he := coord_sum r
  unfold coord at *
  rw [pencil_cons,mul_assoc]
  generalize pencil r * projector = A at *
  simp [Matrix.mul_apply,Fin.sum_univ_three,step,pow_succ]
  linear_combination 2 * he

theorem coord_q (r : List Bool) :
    (coord (false::r) 0,coord (false::r) 1,coord (false::r) 2) =
      (2-coord r 1,-coord r 2,-coord r 0) := by
  have he := coord_sum r
  unfold coord at *
  rw [pencil_cons,mul_assoc]
  generalize pencil r * projector = A at *
  simp [Matrix.mul_apply,Fin.sum_univ_three,step,pow_succ]
  linear_combination 2 * he


end

/-- State at the left of the word. The fourth entry is the moment. -/
def scanMoment : List Bool → ℤ × ℤ × ℤ × ℤ
  | [] => (1,-1,1,1)
  | d :: r =>
    let (a,b,c,m) := scanMoment r
    if d then (2-c,-a,-b,m) else (2-b,-c,-a,m-c)

noncomputable section

theorem scanMoment_spec (r : List Bool) :
    scanMoment r = (coord r 0,coord r 1,coord r 2,moment r) := by
  induction r with
  | nil =>
    have he : link [] = disc := by
      change (projector * 1 * projector) 0 0 = _
      rw [mul_one,proj_square]
      simp [projector]
    norm_num [scanMoment,coord,moment,he,disc,show pencil [] = 1 from rfl,projector,
      derivative_pow]
  | cons d r ih =>
    cases d
    · obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (coord_q r) |>.imp_right Prod.mk.inj
      rw [scanMoment,ih,ha,hb,hc,moment_q]
      rfl
    · obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (coord_p r) |>.imp_right Prod.mk.inj
      rw [scanMoment,ih,ha,hb,hc,moment_p]
      rfl

theorem Square.scan_gap {r : List Bool} {n : ℕ} (h : Square (List.replicate n true ++ r)) :
    2*(n : ℤ) + r.length + r.count true + 3 = 3*(scanMoment r).2.2.2 := by
  rw [scanMoment_spec]
  exact h.moment_gap

end
end Burau4.Compass
