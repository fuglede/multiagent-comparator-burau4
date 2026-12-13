import Proofs.CompassSixStep

/-! The two-gap trace is bilinear in two powers of X. Fixing
their product gives a quadratic equation for either power. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

theorem proj_sandwich (A : PM) :
    projector * A * projector = (projector * A * projector) 0 0 • projector := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [projector,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct] <;> ring

theorem trace_lines (l r : List Bool) :
    (projector * pencil l * projector * pencil r).trace = link l * link r := by
  rw [proj_sandwich,smul_mul_assoc,Matrix.trace_smul,proj_trace]
  rfl

def mixed (l r : List Bool) : ℤ[X] :=
  (planePart * pencil l * projector * pencil r).trace

theorem mixed_eq (l r : List Bool) :
    mixed l r = disc * link (r++l) - link l * link r := by
  rw [mixed,planePart,sub_mul,sub_mul,sub_mul,Matrix.trace_sub,trace_lines,
    smul_mul_assoc,one_mul,smul_mul_assoc,smul_mul_assoc,Matrix.trace_smul,
    Matrix.trace_mul_cycle,← pencil_append,Matrix.trace_mul_comm,proj_trace]
  rfl

def bothPlanes (l r : List Bool) : ℤ[X] :=
  (planePart * pencil l * planePart * pencil r).trace

theorem split_trace (l r : List Bool) (i j : ℕ) :
    disc^2 * (pencil (splitWord l r i j)).trace =
      link l * link r + scale6 i * mixed l r + scale6 j * mixed r l +
      scale6 (i+j) * bothPlanes l r := by
  have he : (disc^2 : ℤ[X]) • pencil (splitWord l r i j) =
      (disc • pencil (extra i)) * pencil l * (disc • pencil (extra j)) * pencil r := by
    rw [splitWord,pencil_append,pencil_append,pencil_append,pow_two,mul_smul]
    simp only [smul_mul_assoc,mul_smul_comm,mul_assoc]
  have hc : (projector * pencil l * planePart * pencil r).trace = mixed r l := by
    rw [mul_assoc (projector * pencil l),Matrix.trace_mul_comm,← mul_assoc,mixed]
  rw [← smul_eq_mul,← Matrix.trace_smul,he,split_power,split_power]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,
    smul_eq_mul,trace_lines,hc,scale6_add]
  unfold mixed bothPlanes
  ring

def targetTrace (l r : List Bool) (s : ℕ) : ℤ[X] :=
  disc^2 * X^(high (l++r)+4*s) - link l * link r - scale6 s * bothPlanes l r

def SplitEquation (l r : List Bool) (s : ℕ) (u : ℤ[X]) : Prop :=
  mixed l r * u^2 + mixed r l * scale6 s = targetTrace l r s * u


theorem disc_ne : disc ≠ 0 := by
  intro h
  have he := congrArg (eval (0 : ℤ)) h
  simp [disc] at he

theorem split_trace_eq (l r : List Bool) (i j : ℕ) :
    (pencil (splitWord l r i j)).trace = X^high (splitWord l r i j) ↔
    scale6 i * mixed l r + scale6 j * mixed r l = targetTrace l r (i+j) := by
  rw [← mul_right_inj' (pow_ne_zero 2 disc_ne),split_trace,split_high,targetTrace]
  constructor <;> intro he <;> linear_combination he

theorem split_equation (l r : List Bool) (i j : ℕ) :
    (pencil (splitWord l r i j)).trace = X^high (splitWord l r i j) ↔
      SplitEquation l r (i+j) (scale6 i) := by
  rw [split_trace_eq,SplitEquation,scale6_add,← mul_right_inj' (scale6_ne i)]
  constructor <;> intro he <;> linear_combination he

theorem split_iff {l r : List Bool} (hc : Closed (l++r)) (ho : (l++r).length % 2 = 1)
    (i j : ℕ) : Square (splitWord l r i j) ↔ SplitEquation l r (i+j) (scale6 i) := by
  have hh := (split_closed l r i j).mpr hc
  have hn := (split_odd l r i j).mpr ho
  rw [← split_equation,trace_iff hh hn]
  exact ⟨Square.eq,fun he => ⟨hh,by omega,he⟩⟩

end
end Burau4.Compass
