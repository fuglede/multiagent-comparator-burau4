import Proofs.CompassOpenTurns

/-! Preserve every cancellation by moving each Polynomial.monomial exponent n
to an integer m close to A*n/N. A strict half-unit error makes m
unique. The new exponents need not be distinct. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def Band (A N D n m : ℕ) := A*n ≤ N*m + D ∧ N*m ≤ A*n + D

variable {A N D E n m i j : ℕ} {p q r s : ℤ[X]}

theorem Band.add (h : Band A N D n m) (g : Band A N E i j) :
    Band A N (D+E) (n+i) (m+j) := by
  unfold Band at *
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem Band.weaken (h : Band A N D n m) (hd : D ≤ E) : Band A N E n m := by
  unfold Band at *
  omega

theorem Band.unique (h : Band A N D n m) (g : Band A N D n j) (hd : 2*D < N) : m = j := by
  unfold Band at *
  rcases lt_trichotomy m j with hh|hh|hh
  · have := Nat.mul_le_mul_left N hh
    rw [Nat.mul_succ] at this
    omega
  · exact hh
  · have := Nat.mul_le_mul_left N hh
    rw [Nat.mul_succ] at this
    omega

inductive Near (A N D : ℕ) : ℤ[X] → ℤ[X] → Prop
  | term (a : ℤ) {n m : ℕ} (h : Band A N D n m) :
      Near A N D (Polynomial.monomial n a) (Polynomial.monomial m a)
  | add {p q r s : ℤ[X]} : Near A N D p q → Near A N D r s → Near A N D (p+r) (q+s)

theorem Near.weaken (h : Near A N D p q) (hd : D ≤ E) : Near A N E p q := by
  induction h with
  | term a h => exact .term a (h.weaken hd)
  | add _ _ h g => exact h.add g

theorem Near.mul (h : Near A N D p q) (g : Near A N E r s) : Near A N (D+E) (p*r) (q*s) := by
  induction h with
  | add _ _ h k => rw [add_mul,add_mul]; exact h.add k
  | term a h =>
    induction g with
    | add _ _ g k => rw [mul_add,mul_add]; exact g.add k
    | term b g =>
      rw [monomial_mul_monomial,monomial_mul_monomial]
      exact .term _ (h.add g)

theorem Near.neg (h : Near A N D p q) : Near A N D (-p) (-q) := by
  induction h with
  | term a h => rw [← map_neg,← map_neg]; exact .term _ h
  | add _ _ h k => rw [neg_add,neg_add]; exact h.add k

theorem Near.sub (h : Near A N D p q) (g : Near A N D r s) : Near A N D (p-r) (q-s) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add g.neg

theorem Near.powers (h : Band A N D n m) : Near A N D (X^n) (X^m) := by
  rw [X_pow_eq_monomial,X_pow_eq_monomial]
  exact .term _ h

theorem Near.one : Near A N D 1 1 := by
  simpa using Near.powers (show Band A N D 0 0 by simp [Band])

theorem Near.zero : Near A N D 0 0 := by
  simpa using Near.term 0 (show Band A N D 0 0 by simp [Band])

theorem Near.image (h : Near A N D p q) (f : ℕ → ℕ)
    (hf : ∀ n m, Band A N D n m → f n = m) :
    p.sum (fun n a => Polynomial.monomial (f n) a) = q := by
  induction h with
  | term a h => rw [sum_monomial_index _ _ (by simp),hf _ _ h]
  | add _ _ h k => rw [sum_add_index _ _ _ (by simp) (by simp),h,k]

theorem Near.transfer (h : Near A N D p q) (g : Near A N D p s) (hd : 2*D < N) : q = s := by
  classical
  let f (n : ℕ) := if he : ∃ m, Band A N D n m then he.choose else 0
  have hf (n m : ℕ) (hm : Band A N D n m) : f n = m := by
    have he : ∃ i, Band A N D n i := ⟨m,hm⟩
    rw [show f n = he.choose from dite_eq_left he]
    exact Band.unique he.choose_spec hm hd
  exact (h.image f hf).symm.trans (g.image f hf)

end
end Burau4.Compass
