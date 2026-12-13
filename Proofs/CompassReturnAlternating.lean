import Proofs.CompassReturnBudget

/-! If both leading pairs agree up to sign, every choice through the exceptional step must switch signs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

def paired (a m t n : ℤ) := (t=a ∧ n=m) ∨ (t= -a ∧ n= -m)

variable {d a m t n f : ℤ} {l : List Bool} {s i : Bool}

theorem Route.paired_case (g : Route a m d t n 0 l s) (p : paired a m t n) (na : a≠0) :
    l=List.replicate l.length true ∧ s=true ∧ d=3*l.length+2 := by
  obtain ⟨e,r,h,z⟩ := g.equation
  rw [show adjustment l 0=0 by simp [adjustment],add_zero,signs] at z
  rw [signs] at e
  have v : m+(if turns l%2=0 then n else -n)=0 := by
    rcases p with ⟨x,y⟩|⟨x,y⟩ <;> split_ifs at e ⊢ <;> omega
  have x := (mul_eq_zero.mp (z.symm.trans v)).resolve_right na
  have b := (statistics (i:=true) l).2.1
  unfold residue at h
  obtain ⟨u,w⟩ := empty_blocks (l:=l) (by omega)
  refine ⟨u,?_,by omega⟩
  rcases h with ⟨_,h|h|h⟩|h
  · omega
  · exact h.1
  · omega
  omega

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j : ℤ}

theorem Data.paired_step (u : Data b p q w k h j a t m n 0)
    (red : FreeGroup.IsReduced (p::q::w)) (d : height b (p::q::w)<height b (q::w))
    (c : succeeds b (r::v)=true) (e : output (Y (p::q::w))=output (Y (r::v)))
    (y : paired a m t n) :
    (Parity.opposite r).2≠p.2 ∧ (h-j=2 ∨ 5≤h-j) := by
  obtain ⟨l,s,r',g,z⟩ := u.route red d c e
  obtain ⟨x,o,i⟩ := z.paired_case y u.ne
  rw [trace] at g
  refine ⟨?_,by omega⟩
  cases l with
  | nil => exact of_decide_eq_true ((List.cons.inj g).1.trans o)
  | cons b l =>
    rw [List.length_cons,List.replicate_succ] at x
    exact of_decide_eq_true ((List.cons.inj g).1.trans (List.cons.inj x).1)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
