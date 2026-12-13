import Proofs.CompassMismatchNonzero

/-! Every reduced nontrivial kernel word has a final stretch of strict decreases at each end. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

open NormalizedReflectionFrame Flank
variable {b : Bool} {u v w : Walk} {p q : Parity.Letter}

structure Terminal (b : Bool) (u : Walk) (p q : Parity.Letter) (v : Walk) : Prop where
  reduced : FreeGroup.IsReduced (p::q::v)
  rise : height b v≤height b (q::v)
  drop : height b (p::q::v)<height b (q::v)
  finish : succeeds b (reverseSigns u)=true

theorem Terminal.same (t : Terminal b u p q v) : p.2=q.2 := by
  by_contra n
  exact t.drop.not_ge (switch_rise t.reduced n t.rise).le

theorem locate_from (h : Kernel (u++p::w)) (r : FreeGroup.IsReduced (p::w))
    (d : height b (p::w)<height b w) (a : succeeds b (reverseSigns u)=true) :
    ∃ (l : Walk) (i j : Parity.Letter) (v : Walk),
      u++p::w=l++i::j::v ∧ Terminal b l i j v := by
  induction w generalizing u p with
  | nil => rw [first_rise] at d; omega
  | cons q w ih =>
    by_cases e : height b w≤height b (q::w)
    · exact ⟨u,p,q,w,rfl,r,e,d,a⟩
    have z := reflected_height (kernel_eq h) b
    rw [z.1,z.2] at d
    have g : succeeds b (reverseSigns (u++[p]))=true := by
      rw [reverse_snoc]
      exact extend_rise a d
    rw [← List.singleton_append (x:=p),← List.append_assoc] at h ⊢
    exact ih h (FreeGroup.isReduced_cons_cons.mp r).2 (lt_of_not_ge e) g

theorem terminal (h : Kernel w) (r : FreeGroup.IsReduced w) (b : Bool) :
    ∃ (u : Walk) (p q : Parity.Letter) (v : Walk), w=u++p::q::v ∧ Terminal b u p q v := by
  cases w with
  | nil => exact (h.1 (map_one exchange)).elim
  | cons p w =>
    have e := closed_start (kernel_eq h) b
    exact locate_from (u:=[]) h r (by omega) rfl

theorem finish_output (h : Kernel (u++v)) : output (Y v)=output (Y (reverseSigns u)) := by
  apply output_equal
  rw [Y_reverse,map_inv,map_inv]
  have e := kernel_eq h
  rw [Y_append,map_mul,map_mul] at e
  exact (inv_eq_of_mul_eq_one_right e).symm

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
