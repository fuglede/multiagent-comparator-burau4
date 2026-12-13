import Proofs.CompassResolveHead

/-! Read a whole exponent by testing when a different level can begin. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

variable {q t : Modulus} {i j r k l m : ℤ} {x y : F2}

theorem Tail.separate (a : Tail i x) (b : Tail i y) (nz : k≠0) :
    output (generator i k*x) ≠ output y := by
  intro e
  have t := a.quiet nz
  rcases b with rfl|⟨j,l,p,s⟩
  · exact distinct t.1 e
  obtain ⟨rfl,_⟩ := identify p t e
  simp at s

theorem Tail.read (a : Tail i x) (b : Tail i y)
    (e : output (generator i k*x) = output (generator i l*y)) :
    k=l ∧ output x=output y := by
  have s : generator i k*x=generator i l*(generator i (k-l)*x) := by
    simp only [generator,sub_eq_add_neg,zpow_add,zpow_neg]
    group
  rw [s] at e
  have h := output_cancel _ e
  have t : k-l=0 := by
    by_contra z
    exact a.separate b z h
  exact ⟨by omega,by simpa [t,generator] using h⟩

inductive Parsed : F2 → Prop
  | one : Parsed 1
  | cons {x : F2} {i k : ℤ} (rest : Parsed x) (tail : Tail i x)
      (head : Recognizable (frontCol i k (generator i k*x))) : Parsed (generator i k*x)

theorem Parsed.decode (a : Parsed x) (b : Parsed y) (e : output x=output y) : x=y := by
  induction a generalizing y with
  | one =>
    cases b with
    | one => rfl
    | cons _ _ r => exact (distinct r.1.1 e.symm).elim
  | @cons x i k _ s p ih =>
    cases b with
    | one => exact (distinct p.1.1 e).elim
    | @cons y j l u t r =>
      obtain ⟨rfl,_⟩ := identify r p.1 e
      obtain ⟨rfl,h⟩ := s.read t e
      rw [ih u h]

theorem Parsed.injective (a : Parsed x) (b : Parsed y)
    (e : rho (foldFree x)=rho (foldFree y)) : x=y := a.decode b (output_equal e)

theorem parsed (h : Modes.Path q i j k x) : Parsed x := by
  induction h with
  | @start q i k nz m =>
    have r := recognized (Modes.Path.start i nz m)
    rw [← mul_one (generator i k)] at r ⊢
    exact .cons .one (.inl rfl) r
  | @more q u i j r k l x t s same turn nz m ih =>
    exact .cons ih (.inr ⟨_,_,recognized t,by omega⟩)
      (recognized (t.more s same turn nz m))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
