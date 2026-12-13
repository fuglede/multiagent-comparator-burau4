import Proofs.CompassParityCuts

/-! Two cuts suffice if there are at most two defective links around the cycle. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open Flank

variable {p q : Letter} {t : ℤ} {v w : Walk}

theorem perfect (a : faults t p w=0) : RegularWalk t (p::w) := by
  induction w generalizing p with
  | nil => exact List.isChain_singleton _
  | cons q w ih =>
    rw [faults,Nat.add_eq_zero_iff] at a
    exact .cons_cons (cost_zero.mp a.1) (ih a.2)

theorem divide (a : faults t p w≤1) :
    ∃ r s, p::w = (p::r)++s ∧ RegularWalk t (p::r) ∧ RegularWalk t s := by
  induction w generalizing p with
  | nil => exact ⟨[],[],rfl,List.isChain_singleton _,List.isChain_nil⟩
  | cons q w ih =>
    rw [faults] at a
    by_cases h : cost t p q=0
    · obtain ⟨r,s,e,b,c⟩ := ih (p:=q) (by omega)
      exact ⟨q::r,s,congrArg (p :: ·) e,List.IsChain.cons_cons (cost_zero.mp h) b,c⟩
    exact ⟨[],q::w,rfl,List.isChain_singleton _,perfect (by omega)⟩

theorem internal (h : Kernel (p::w)) (t : ℤ) : 2 ≤ faults t p w := by
  by_contra! a
  obtain ⟨r,s,e,b,c⟩ := divide (show faults t p w ≤ 1 by omega)
  rw [e] at h
  exact no_cut h b c

theorem append_cost (t : ℤ) (p q : Letter) (w : Walk) :
    faults t p (w++[q])=faults t p w + cost t ((p::w).getLast (by simp)) q := by
  induction w generalizing p with
  | nil => simp [faults]
  | cons a w ih => simp [faults,ih,add_assoc]

theorem cyclic_rotate (t : ℤ) (p q : Letter) (w : Walk) :
    cyclic t (p::q::w) = cyclic t (q::w++[p]) := by
  rw [List.cons_append,cyclic,cyclic,List.cons_append,faults,append_cost t q _ (w++[p])]
  simp [add_comm]

theorem initial_segment (h : Kernel (p::(w++v))) (a : cyclic t (p::(w++v))≤2) :
    faults t p w=0 := by
  induction w generalizing p v with
  | nil => rfl
  | cons q w ih =>
    have b := a
    rw [List.cons_append,cyclic,List.cons_append,faults] at b
    have g : Kernel (q::(w++v)++[p]) := rotate (v:=[p]) h
    rw [List.cons_append,cyclic_rotate] at a
    have r := internal g t
    rw [List.cons_append,List.append_assoc] at g
    rw [List.cons_append,List.append_assoc] at a
    have u := ih g a
    rw [faults,u,add_zero]
    change 2 ≤ faults t q ((w++v)++[p]) at r
    omega

theorem three (h : Kernel w) (t : ℤ) : 3≤cyclic t w := by
  cases w with
  | nil => exact (h.1 (map_one exchange)).elim
  | cons p w =>
    by_contra! e
    have u := initial_segment (p:=p) (w:=w) (v:=[]) (t:=t) (by simpa using h)
      (by simpa using (show cyclic t (p::w)≤2 by omega))
    have := internal h t
    omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
