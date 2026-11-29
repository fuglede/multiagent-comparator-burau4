import Proofs.LaurentLeadingProducts
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The polynomial factors and their surviving leading plane at infinity. -/

namespace Burau4.ExteriorOddEndpoint

open Polynomial LaurentLeadingProducts
open scoped Matrix

noncomputable section

private abbrev Pol := Polynomial ℤ

def runPower (k : ℕ) : Pol := X^(3*k)

/-- One right multiplication by the two-dimensional part of the reversed pair. -/
def row (base : Pol × Pol) : ℕ → Pol × Pol
  | 0 => base
  | k+1 =>
    let p := row base k
    (p.2 + (p.1-p.2)*(X-X^2+X^3), p.2 + (p.1-p.2)*(X-X^2))

def xi (k : ℕ) : Pol × Pol := row (1-X^4, 1+X^3) k
def eta (k : ℕ) : Pol × Pol := row (1+X^3, 1-X^2) k

theorem row_sub (base : Pol × Pol) (k : ℕ) :
    (row base k).2-(row base k).1 = runPower k * (base.2-base.1) := by
  induction k with
  | zero => simp [row, runPower]
  | succ k ih =>
    calc
      _ = X^3 * ((row base k).2-(row base k).1) := by simp only [row]; ring
      _ = _ := by
        rw [ih]
        simp only [runPower, Nat.mul_succ, pow_add]
        ring

theorem xi_sub (k : ℕ) : (xi k).2-(xi k).1 = X^3*runPower k*(1+X) := by
  rw [xi, row_sub]
  ring

theorem eta_sub (k : ℕ) : (eta k).2-(eta k).1 = -(X^2*runPower k*(1+X)) := by
  rw [eta, row_sub]
  ring

/-- The two evolving rows have a constant polynomial combination. -/
theorem xi_add_X_eta (k : ℕ) :
    (xi k).1+X*(eta k).1 = 1+X ∧ (xi k).2+X*(eta k).2 = 1+X := by
  induction k with
  | zero => constructor <;> simp only [xi,eta,row] <;> ring
  | succ k ih =>
    have h (a : Pol) :
        ((xi k).2+((xi k).1-(xi k).2)*a)+X*((eta k).2+((eta k).1-(eta k).2)*a) =
          1+X := by
      calc
        _ = ((xi k).2+X*(eta k).2)+
            (((xi k).1+X*(eta k).1)-((xi k).2+X*(eta k).2))*a := by ring
        _ = _ := by rw [ih.1,ih.2,sub_self,zero_mul,add_zero]
    exact ⟨h (X-X^2+X^3),h (X-X^2)⟩

/-- All dependence of the first eta entry on the run index is carried
by the single power of `X`. -/
theorem eta_closed_form (k : ℕ) :
    (1+X+X^2)*(eta k).1 = (1+X)*(1+(1+X^2)*(X^2*runPower k)) := by
  induction k with
  | zero => simp only [eta,row,runPower,Nat.mul_zero,pow_zero]; ring
  | succ k ih =>
    have hstep : (eta (k+1)).1 =
        (eta k).1+(X-X^2+X^3-1)*(X^2*runPower k*(1+X)) := by
      calc
        _ = (eta k).1-(X-X^2+X^3-1)*((eta k).2-(eta k).1) := by
          simp only [eta,row]
          ring
        _ = _ := by rw [eta_sub]; ring
    have hpow : runPower (k+1) = X^3*runPower k := by
      rw [runPower,Nat.mul_succ,pow_add,mul_comm,runPower]
    rw [hstep,mul_add,ih,hpow]
    ring

private theorem row_regular (base : Pol × Pol)
    (h : ∃ a b : Pol, base = (1+X^2*a, 1+X^2*b)) (k : ℕ) :
    ∃ a b : Pol, row base k = (1+X^2*a, 1+X^2*b) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨a,b,hk⟩ := ih
    refine ⟨b+(a-b)*(X-X^2+X^3), b+(a-b)*(X-X^2), ?_⟩
    simp only [row, hk, Prod.mk.injEq]
    constructor <;> ring

private theorem xi_regular (k : ℕ) :
    ∃ a b : Pol, xi k = (1+X^2*a, 1+X^2*b) :=
  row_regular _ ⟨-X^2, X, by exact Prod.ext (by ring) (by ring)⟩ k

private theorem eta_regular (k : ℕ) :
    ∃ a b : Pol, eta k = (1+X^2*a, 1+X^2*b) :=
  row_regular _ ⟨X, -1, by exact Prod.ext (by ring) (by ring)⟩ k

private theorem coeff_one_mul (a b : Pol) :
    (a*b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0,1),(1,0)} := by decide
  simp [h]

private theorem eval_xi (k : ℕ) : (xi k).1.eval 0 = 1 := by
  obtain ⟨a,b,h⟩ := xi_regular k
  simp [h]

private theorem eval_eta (k : ℕ) : (eta k).1.eval 0 = 1 := by
  obtain ⟨a,b,h⟩ := eta_regular k
  simp [h]

private theorem coeff_xi (k : ℕ) : (xi k).1.coeff 1 = 0 := by
  obtain ⟨a,b,h⟩ := xi_regular k
  simp [h, coeff_one_mul, Polynomial.coeff_one]

private theorem coeff_eta (k : ℕ) : (eta k).1.coeff 1 = 0 := by
  obtain ⟨a,b,h⟩ := eta_regular k
  simp [h, coeff_one_mul, Polynomial.coeff_one]

private theorem eval_runPower (k : ℕ) : (runPower k).eval 0 = if k=0 then 1 else 0 := by
  cases k <;> simp [runPower, Nat.mul_succ]

/-- The polynomial table for a lower interval in the common frame. -/
def low (s : ℤ) (k : ℕ) : P :=
  !![0, -(xi k).1, -(X^2*runPower k*(1+X));
     -(X*runPower k*(1+X)), C s*(eta k).1, -(C s*X*runPower k*(1+X));
     -(X^2*runPower k*(1+X)), 0, 0]

/-- The corresponding table when the magnitude is one higher. -/
def high (s : ℤ) (k : ℕ) : P :=
  !![0, -(X*(xi k).1), -(X^3*runPower k*(1+X));
     -(runPower k*(1+X)), C (-s)*(eta k).1, C s*X*runPower k*(1+X);
     -(X*runPower k*(1+X)), 0, 0]

private theorem constant_low (s : ℤ) (k : ℕ) :
    constant (low s k) = !![0,-1,0; 0,s,0; 0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [constant, low, eval_xi, eval_eta]

private theorem constant_high (s : ℤ) (k : ℕ) :
    constant (high s k) = !![0,0,0; -(if k=0 then 1 else 0),-s,0; 0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [constant, high, eval_eta, eval_runPower]

private def linear (p : P) : Z := p.map (fun f => f.coeff 1)

private theorem linear_mul (p q : P) :
    linear (p*q) = linear p * constant q + constant p * linear q := by
  ext i j
  simp [linear, constant, Matrix.mul_apply, Fin.sum_univ_three, coeff_one_mul,
    Polynomial.coeff_zero_eq_eval_zero]
  ring

private theorem linear_low (s : ℤ) (k : ℕ) :
    linear (low s k) =
      let d : ℤ := if k=0 then 1 else 0
      !![0,0,0; -d,0,-s*d; 0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linear, low, coeff_xi, coeff_eta, coeff_one_mul,
      Polynomial.coeff_zero_eq_eval_zero, eval_runPower]
  split <;> simp_all

private theorem linear_high_zero (s : ℤ) :
    linear (high s 0) = !![0,-1,0; -1,0,s; -1,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linear, high, coeff_eta, coeff_one_mul,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_one, eval_xi, runPower]

private theorem constant_delayed_zero (s : ℤ) (k : ℕ) (hs : s*s=1) :
    constant (high s 0 * low s k) = 0 := by
  rw [map_mul, constant_low, constant_high]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hs, neg_mul]

private theorem linear_delayed (s : ℤ) (k : ℕ) (hs : s*s=1) :
    linear (high s 0 * low s k) =
      let d : ℤ := if k=0 then 1 else 0
      !![0,-s,0; s*d,1,d; 0,1,0] := by
  rw [linear_mul, linear_low, linear_high_zero, constant_low, constant_high]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, ← mul_assoc, hs]
  split <;> simp_all

def block (s : ℤ) (k l : ℕ) : P :=
  if l=0 then (high s l * low s k).map Polynomial.divX else high s l * low s k

theorem delayed_factor (s : ℤ) (k : ℕ) (hs : s*s=1) :
    (X : Pol) • block s k 0 = high s 0 * low s k := by
  ext i j n
  have hz := congrFun (congrFun (constant_delayed_zero s k hs) i) j
  have hzero : ((high s 0 * low s k) i j).coeff 0 = 0 := by
    simpa [constant, Polynomial.coeff_zero_eq_eval_zero] using hz
  have h := Polynomial.X_mul_divX_add ((high s 0 * low s k) i j)
  rw [hzero, map_zero, add_zero] at h
  simpa [block, smul_eq_mul] using congrArg (fun f : Pol => f.coeff n) h

private theorem constant_delayed (s : ℤ) (k : ℕ) (hs : s*s=1) :
    constant (block s k 0) =
      let d : ℤ := if k=0 then 1 else 0
      !![0,-s,0; s*d,1,d; 0,1,0] := by
  rw [← linear_delayed s k hs]
  ext i j
  simp [constant, block, linear, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]

private theorem constant_undelayed (s : ℤ) (k l : ℕ) (hl : l ≠ 0) (hs : s*s=1) :
    constant (block s k l) = !![0,0,0; 0,-1,0; 0,0,0] := by
  rw [block, ite_eq_right hl, map_mul, constant_low, constant_high, ite_eq_right hl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hs, neg_mul]

def plane (s u v : ℤ) : Fin 3 → ℤ := ![-s*v,u,v]

theorem block_on_plane (s : ℤ) (k l : ℕ) (u v : ℤ) (hs : s*s=1) :
    constant (block s k l) *ᵥ plane s u v =
      if l=0 then plane s u u else plane s (-u) 0 := by
  by_cases hl : l=0
  · subst l
    rw [constant_delayed s k hs, ite_eq_left rfl]
    funext i
    fin_cases i <;> simp [plane, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    by_cases hk : k=0 <;> simp [hk, ← mul_assoc, hs]
  · rw [constant_undelayed s k l hl hs, ite_eq_right hl]
    funext i
    fin_cases i <;> simp [plane, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem product_leading_nonzero (s : ℤ) (pairs : List (ℕ × ℕ)) (hs : s*s=1) :
    constant (pairs.map (fun p => block s p.1 p.2)).prod ≠ 0 := by
  have move : ∀ (w : List (ℕ × ℕ)) (u v : ℤ), u ≠ 0 →
      ∃ a b : ℤ, a ≠ 0 ∧
        constant (w.map (fun p => block s p.1 p.2)).prod *ᵥ plane s u v = plane s a b := by
    intro w
    induction w with
    | nil => intro u v hu; exact ⟨u,v,hu,by simp⟩
    | cons p w ih =>
      intro u v hu
      obtain ⟨a,b,ha,hab⟩ := ih u v hu
      simp only [List.map_cons, List.prod_cons, map_mul, ← Matrix.mulVec_mulVec, hab,
        block_on_plane s _ _ a b hs]
      split
      · exact ⟨a,a,ha,rfl⟩
      · exact ⟨-a,0,neg_ne_zero.mpr ha,rfl⟩
  obtain ⟨a,b,ha,h⟩ := move pairs 1 0 one_ne_zero
  intro hz
  have hp := congrFun h (1 : Fin 3)
  exact ha (by simpa [hz, plane] using hp.symm)

/-- A single interval between weight-dependent frames, with the coordinate
sum unscaled and incoming cost `d`. -/
def varying (s : ℤ) (k d : ℕ) : P :=
  !![0, -(xi k).1, -(X^3*runPower k*(1+X));
     -(X^d*(1+X)), C s*(eta k).1, -(C s*X^2*runPower k*(1+X));
     -(X^d*(1+X)), 0, 0]

theorem constant_varying (s : ℤ) (k d : ℕ) :
    constant (varying s k d) =
      let e : ℤ := if d=0 then 1 else 0
      !![0,-1,0; -e,s,0; -e,0,0] := by
  cases d <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [constant, varying, eval_xi, eval_eta]

end

end Burau4.ExteriorOddEndpoint
