import Proofs.CompassResolveUnit

/-! The correct pivot is the only one passing the degree test at both Laurent ends. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

variable {v w : Col} {q : Modulus} {p f a b i j h k l : ℤ} {d : Bool}

theorem left_loud (x : Col.Peak v.x i) (y : Col.Cap v.y (i-1)) (c : Col.Cap v.c (i-1)) :
    ¬Quiet v := by
  intro e
  apply e.excludes (g:=i)
  · exact (x.add y (by omega)).cap.add (slope_mark.cap.mul c) le_rfl (by omega)
  exact (x.add (y.shift (-1)) (by omega)).add ((long_mark.cap.shift (-1)).mul c) (by omega)

theorem c_loud (x : Col.Cap v.x (i-1)) (y : Col.Cap v.y i) (c : Col.Peak v.c i) :
    ¬Quiet v := by
  intro e
  apply e.excludes (g:=i)
  · exact (x.add y (j:=i) (by omega) le_rfl).add
      (slope_mark.cap.mul c.cap) le_rfl (by omega)
  have z := ((long_mark.peak (by decide)).shift (-1)).mul c
  rw [show -1+(1:ℤ)+i=i by omega] at z
  exact z.after (x.add (y.shift (-1)) (j:=i-1) le_rfl (by omega)) (by omega)

theorem distant (r : Bounds v i j) (e : Quiet (pivot d k v)) : -1≤k := by
  by_contra! h
  have a := r.xy
  have b := r.yx
  cases d
  · exact left_loud (v:=pivot false k v) (r.x.shift (-k))
      ((r.y.cap.shift k).mono (by omega)) (r.cx.mono (by omega)) e
  exact left_loud (v:=pivot true k v) (r.y.shift (-k))
    ((r.x.cap.shift k).mono (by omega)) (r.cy.mono (by omega)) e

theorem regular_choice (r : Col.Regular v i) (a : Quiet v) (s : k≤1) (u : d=true → k≠1)
    (e : Quiet (pivot d k v)) : d=false ∧ k=0 := by
  have t := distant (regular_bounds r) e
  rcases show k= -1 ∨ k=0 ∨ k=1 by omega with rfl|rfl|rfl <;> cases d
  · exact (left_loud (v:=pivot false (-1) v) (r.x.shift (- -1))
      ((r.y.shift (-1)).mono (by omega)) (r.c.cap.mono (by omega)) e).elim
  · exact (a.switch e).elim
  · exact ⟨rfl,rfl⟩
  · exact (c_loud (v:=pivot true 0 v) ((r.y.shift (-0)).mono (by omega))
      ((r.x.cap.shift 0).mono (by omega)) r.c e).elim
  · exact (c_loud (v:=pivot false 1 v) ((r.x.cap.shift (-1)).mono (by omega))
      ((r.y.shift 1).mono (by omega)) r.c e).elim
  exact (u rfl rfl).elim



def BothQuiet (v : Col) := Quiet v ∧ Quiet v.dual

def Recognizable (v : Col) :=
  BothQuiet v ∧ (∃ i j, Bounds v i j) ∧ (∃ i j, Bounds v.dual i j) ∧
    ((∃ i, Col.Regular v i) ∨ ∃ i, Col.Regular v.dual i)

theorem Recognizable.locate (a : Recognizable v) (e : BothQuiet (pivot d k v)) :
    d=false ∧ k=0 := by
  obtain ⟨⟨t,u⟩,⟨_,_,r⟩,⟨_,_,s⟩,h⟩ := a
  obtain ⟨x,y⟩ := e
  rw [dual_pivot] at y
  have b := distant r x
  have c := distant s y
  rcases h with ⟨i,z⟩|⟨i,z⟩
  · apply regular_choice z t (by omega) _ x
    rintro rfl rfl
    exact u.switch y
  have n : d=true → -k≠1 := by
    rintro rfl j
    rw [show k= -1 by omega] at x
    exact t.switch x
  obtain ⟨f,g⟩ := regular_choice z u (by omega) n y
  exact ⟨f,by omega⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
