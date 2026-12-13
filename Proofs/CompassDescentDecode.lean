import Proofs.CompassDescentWidth

/-! The bottom-right entry alone decides whether growth suffices for the one-column decoder. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

open NormalizedReflectionFrame

variable {v w : Walk} {p q : Parity.Letter} {b : Bool}

theorem Ascending.reduced (a : Ascending w) : FreeGroup.IsReduced w := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have g := growing_cons.mp (ascent_iff.mp a)
    exact reduced_step (ih (ascending_cons.mp a).2) g.2 g.1.le

theorem Ascending.readable (a : Ascending w) : Readable (Y w) := by
  induction w with
  | nil => rw [show Y []=1 from map_one exchange]; exact .one
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    obtain ⟨m,n⟩ := ascending_cons.mp a
    have r := m.paired
    change Balance.Paired (frontCol i (sign d) (Y ((i,d)::w))) at r
    rw [Y_cons] at r ⊢
    exact .cons (ih n) r (by cases d <;> decide)

theorem Growing.end_unique {m n : ℤ} (a : Growing v) (c : Growing w)
    (e : rho (foldFree (Y v*crossGen^m))=rho (foldFree (Y w*crossGen^n))) :
    v=w ∧ m=n := by
  have f := ascent_iff.mpr a
  have g := ascent_iff.mpr c
  exact Parity.end_unique f.reduced g.reduced f.readable g.readable e

def Weak (b : Bool) (w : Walk) := ∀ u p v, w=u++p::v → height b v ≤ height b (p::v)

theorem Weak.tail (a : Weak b (p::w)) : Weak b w :=
  fun u q v e => a (p::u) q v (congrArg (p :: ·) e)

theorem Weak.decode (a : Weak b v) (c : Weak b w)
    (s : v.map Prod.snd=w.map Prod.snd) (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil => simpa using s
  | cons p v ih =>
    cases w with
    | nil => simp at s
    | cons q w =>
      simp only [List.map_cons,List.cons.injEq] at s
      have g := same_sign_level (a [] p v rfl) (c [] q w rfl) s.1 e
      subst q
      obtain ⟨i,d⟩ := p
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih a.tail c.tail s.2 (output_cancel _ e))

theorem succeeds_weak (a : succeeds b w=true) : Weak b w := by
  intro u p v e
  have t := climbs a u p v e
  rw [show (observed b v).degree=_ from measured _ _,
    show (observed b (p::v)).degree=_ from measured _ _,WithBot.coe_lt_coe] at t
  exact t.le

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
