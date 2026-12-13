import Proofs.CompassResolveSlice

/-! A positive power always leaves the set of possible adjacent inputs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

variable {v w : Col} {q : Modulus} {p f a b i j h k l : ℤ} {d : Bool}
variable {n : ℕ}

def Escaped (v : Col) := BothQuiet v ∨ Small v ∨ Small v.dual

theorem Escaped.dual : Escaped v.dual ↔ Escaped v := by
  simp only [Escaped,BothQuiet,Col.dual_dual]
  tauto

def StrongAt (v : Col) := ∃ p f, Gap v p f
def Balanced (v : Col) := StrongAt v ∧ StrongAt v.dual ∧ CrossBound v

theorem Balanced.dual (e : Balanced v) : Balanced v.dual :=
  ⟨e.2.1,by rw [Col.dual_dual]; exact e.1,e.2.2.dual⟩

theorem Balanced.recognize (e : Balanced v) : Recognizable v := by
  obtain ⟨⟨_,_,a⟩,⟨_,_,b⟩,_⟩ := e
  exact ⟨⟨a.quiet,b.quiet⟩,⟨_,_,regular_bounds a.reg⟩,⟨_,_,regular_bounds b.reg⟩,
    .inl ⟨_,a.reg⟩⟩

theorem Balanced.before (e : Balanced v) (d : Bool) : ¬Escaped (pivot d 1 v) := by
  obtain ⟨⟨_,_,a⟩,⟨_,_,b⟩,_⟩ := e
  unfold Escaped BothQuiet
  rw [dual_pivot]
  rintro (h|h|⟨i,u,_,t⟩)
  · exact b.minus_loud d h.2
  · exact a.plus_large d h
  exact b.minus_loud d ⟨i,u,t⟩

theorem Balanced.input (e : Balanced v) (d : Bool) (t : |k|=1) :
    ¬Escaped (pivot d k v) := by
  rw [abs_eq_max_neg] at t
  rcases show k=1 ∨ k= -1 by omega with rfl|rfl
  · exact e.before d
  rw [← Escaped.dual,dual_pivot,neg_neg]
  exact e.dual.before d

theorem EvenAt.after (e : EvenAt v j) (t : 0<n) : Quiet (Col.run n v) :=
  after_power e.flat e.low.cap t

theorem Balanced.after_flip (e : Balanced v) (t : 0<n) :
    BothQuiet (Col.run n (pivot true 1 v)) := by
  obtain ⟨⟨_,_,a⟩,⟨_,_,b⟩,_⟩ := e
  rw [BothQuiet,dual_run,dual_pivot]
  refine ⟨after_power (v:=change 1 v) a.plus.flat ?_ t,b.minus.after t⟩
  rw [minus_fixed]
  exact a.low.mono (by have := a.diff; omega)



theorem Balanced.after_like (e : Balanced v) (t : 0<n) :
    Escaped (Col.run n (pivot false 1 v)) := by
  obtain ⟨⟨p,f,a⟩,⟨i,j,b⟩,u⟩ := e
  unfold Escaped BothQuiet
  rw [dual_run,dual_pivot]
  have r := b.left
  by_cases z : p-f-2 < (n:ℤ)
  · left
    refine ⟨?_,r.after t⟩
    refine ⟨1+f,by rw [flat_run]; exact a.right.flat,?_⟩
    rw [minus_run]
    change Col.Cap (T (-(n:ℤ))*Col.minus (change (-1) v).swap) _
    rw [minus_swap,plus_fixed]
    exact ((a.up.cap.shift (-1)).shift (-(n:ℤ))).mono (by omega)
  right; right
  refine ⟨i,by rw [flat_run]; exact r.flat,?_,?_⟩
  · rw [plus_run]
    change Col.Cap (T (n:ℤ)*Col.plus (change 1 v.dual).swap) _
    rw [plus_swap,minus_fixed]
    exact (((a.cross b u).shift 1).shift (n:ℤ)).mono (by omega)
  rw [minus_run]
  exact (r.low.cap.shift (-(n:ℤ))).mono (by omega)

theorem Balanced.after (e : Balanced v) (d : Bool) (t : |k|=1) (l : 0<n) :
    Escaped (Col.run n (pivot d k v)) := by
  have pos (v : Col) (b : Balanced v) : Escaped (Col.run n (pivot d 1 v)) := by
    cases d
    · exact b.after_like l
    exact .inl (b.after_flip l)
  rw [abs_eq_max_neg] at t
  rcases show k=1 ∨ k= -1 by omega with rfl|rfl
  · exact pos _ e
  rw [← Escaped.dual,dual_run,dual_pivot,neg_neg]
  exact pos _ e.dual
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
