import Proofs.CompassDepthUnit

/-! The integer count is the actual maximal matching length, and the other shift is unique. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {t : Counter} {n : ℤ}

theorem exact_depth (g : compute b q w=some t) (u : p.2=q.2) (l : 0<n) :
    depth b p q w n ↔
      Parity.orient b (disp p q)=t.shift ∧ n≤t.matched := by
  have a := (result g).1
  unfold correct Counter.fits at a
  rw [depth,errorAt,straight_input u,c_point]
  constructor
  · intro f
    have x := (a.c.peak (by decide)).neg.after f (by omega)
    rw [add_neg_cancel_right] at x
    have e := a.align x
    rw [← e] at f
    exact ⟨e.symm,by have := a.lead.peak.le f; omega⟩
  rintro ⟨e,h⟩
  rw [e]
  exact a.lead.peak.cap.mono (by omega)

theorem exact_fall (g : compute b q w=some t) (u : p.2=q.2) :
    height b (p::q::w)<height b (q::w) ↔
      Parity.orient b (disp p q)=t.shift ∧ 2≤t.matched :=
  drop_iff.trans (exact_depth g u (by decide))

theorem competitor (g : compute b q w=some t) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) (n : q≠p) :
    Continuation.initial p.2 (p::v)<(p::v).length ∧
      2*(Continuation.initial p.2 (p::v) : ℤ)+3 ≤ t.matched ∧
      ∀ d, 2≤Excess.minority d (q::w) := by
  obtain ⟨a,u⟩ := result g
  obtain ⟨l,h⟩ := LocalShape.bound a u.success c e n
  exact ⟨l,by omega,two_each u c e n⟩

theorem unit_iff : (compute b q w).isSome=true ↔ uniform b (q::w) := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨_,h⟩ => (result h).2,complete⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
