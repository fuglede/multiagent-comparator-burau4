import Proofs.CompassMismatchTerminal

/-! An unconditional alternative at the last height peak of a reduced kernel word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

open NormalizedReflectionFrame Flank
variable {b : Bool} {u v w : Walk} {p q : Parity.Letter} {j a t : ℤ}

def required (b : Bool) (p q : Parity.Letter) (v : Walk) :=
  ∃ j a t : ℤ,
    Mark (observed b (q::v)) (height b (q::v)) a ∧ a≠0 ∧
    Mark (errorAt b p q v) j t ∧ t≠0 ∧ j+2≤height b (q::v) ∧
    (|t|=|a| ∨ ¬Col.Cap (leadX b q v+observed b (q::v)) (j+1))

theorem Terminal.force (e : Terminal b u p q v) (h : Kernel (u++p::q::v)) :
    required b p q v := by
  obtain ⟨j,l,f,_⟩ := finite_ends (error_ne b p q v)
  have x := measured b (q::v)
  have y : Col.Peak (errorAt b p q v) j := f.hi
  have m := y.le (drop_iff.mp e.drop)
  have na := coeff_ne x
  have nt := coeff_ne y
  refine ⟨j,_,_,⟨x.cap,rfl⟩,na,⟨y.cap,rfl⟩,nt,by omega,?_⟩
  by_cases c : Col.Cap (leadX b q v+observed b (q::v)) (j+1)
  · left
    by_contra g
    let i := Parity.orient b (disp p q)
    have z : Control b p q v i (height b (q::v)) j
        ((observed b (q::v)).coeff (height b (q::v))) ((errorAt b p q v).coeff j) := by
      refine ⟨⟨x.cap,rfl⟩,⟨y.cap,rfl⟩,?_,na,nt,fun t => g (congrArg abs t),
        fun t => g (by rw [t,abs_neg])⟩
      rw [incoming,show changeDir p q=false by simp [changeDir,e.same,Crest.flip]]
      change Col.Cap (T i*(T (-i)*leadX b q v)+_) _
      rw [← mul_assoc,← T_add,add_neg_cancel,T_zero,one_mul]
      exact c
    exact z.exclude e.reduced e.drop e.finish (finish_output h)
  exact .inr c

def forcedPeak (b : Bool) (w : Walk) :=
  ∃ (u : Walk) (p q : Parity.Letter) (v : Walk), w=u++p::q::v ∧
    Terminal b u p q v ∧ p.2=q.2 ∧ required b p q v

theorem kernel_peak (h : Kernel w) (r : FreeGroup.IsReduced w) (b : Bool) :
    forcedPeak b w := by
  obtain ⟨u,i,l,v,rfl,e⟩ := terminal h r b
  exact ⟨u,i,l,v,rfl,e,e.same,e.force h⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Mismatch
