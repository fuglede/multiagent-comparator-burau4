import Proofs.CompassParityBinary

/-! Two regular arcs with independent parity choices exclude a kernel word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame Flank

abbrev Letter := ℤ × Bool

variable {p q : Letter} {t u : ℤ} {v w : Walk}

theorem RegularWalk.reverse (a : RegularWalk t w) : RegularWalk t (reverseSigns w) := by
  let f : Letter → Letter := fun x => (x.1,!x.2)
  have e : reverseSigns w = (w.map f).reverse := by
    clear a
    induction w with
    | nil => rfl
    | cons x w ih => obtain ⟨i,d⟩ := x; simp [reverseSigns,f] at ih ⊢; exact ih
  rw [e,RegularWalk,List.isChain_reverse,List.isChain_map]
  apply List.IsChain.imp _ a
  rintro ⟨i,b⟩ ⟨j,d⟩ h
  cases b <;> cases d <;> simp [link,f] at * <;> omega

theorem kernel_eq (a : Kernel w) : rho (foldFree (Y w))=1 := by
  have t := rho_eq.mp (a.2.trans X_one.symm)
  simpa using t

theorem no_cut (h : Kernel (v++w)) (a : RegularWalk t v) (b : RegularWalk u w) : False := by
  apply no_quotient h.1 (kernel_eq h) _ _ a.readable b.reverse.readable
  rw [Y_append,Y_reverse,inv_inv]

theorem rotate (h : Kernel (v++w)) : Kernel (w++v) := by
  have e : Y (w++v)=(Y v)⁻¹*Y (v++w)*Y v := by rw [Y_append,Y_append,inv_mul_cancel_left]
  refine ⟨?_,by rw [e,X_mul,X_mul,h.2,mul_one,← X_mul,inv_mul_cancel,X_one]⟩
  intro t
  rw [e] at t
  exact h.1 (by simpa [mul_assoc] using congrArg (fun x => Y v*x*(Y v)⁻¹) t)

def cost (t : ℤ) (p q : Letter) : ℕ := by
  unfold Letter at *
  exact if p.2=q.2 then (if 2 ∣ p.1-q.1-t then 0 else 1)
    else (if 2 ∣ p.1-q.1 then 1 else 0)

def faults (t : ℤ) : Letter → Walk → ℕ
  | _,[] => 0
  | p,q::w => cost t p q + faults t q w

def cyclic (t : ℤ) : Walk → ℕ
  | [] => 0
  | p::w => faults t p (w++[p])

theorem cost_zero : cost t p q=0 ↔ link t p q := by
  unfold cost link; split_ifs <;> simp_all

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
