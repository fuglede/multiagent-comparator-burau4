import Proofs.CompassBalanceReadout

/-! A word can be reconstructed one signed level letter at a time. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open NormalizedReflectionFrame

inductive Readable : F2 → Prop
  | one : Readable 1
  | cons {x : F2} {i k d : ℤ} (t : Readable x)
      (head : Paired (frontCol i k (generator i d*x)))
      (s : d=if k<0 then -1 else 1) : Readable (generator i d*x)

variable {i j k l : ℤ} {x y : F2}

theorem Readable.decode (a : Readable x) (b : Readable y) (e : output x=output y) : x=y := by
  induction a generalizing y with
  | one =>
    cases b with
    | one => rfl
    | cons _ p _ => exact (different p e.symm).elim
  | @cons x i k d _ p s ih =>
    cases b with
    | one => exact (different p e).elim
    | @cons y j l f t q h =>
      obtain ⟨rfl,u⟩ := identify p q e
      have z : d=f := by simp only [s,h,u]
      rw [← z] at e ⊢
      exact congrArg (generator i d * ·) (ih t (output_cancel (generator i d) e))

theorem Readable.powers (a : Readable x) (i : ℤ)
    (test : ∀ k : ℤ, k≠0 → Paired (frontCol i k (generator i k*x))) (k : ℤ) :
    Readable (generator i k*x) := by
  suffices h : ∀ n : ℕ, ∀ k : ℤ, k.natAbs=n → Readable (generator i k*x) from h _ k rfl
  intro n
  induction n with
  | zero =>
    intro k t
    rw [show k=0 by omega]
    simpa [generator] using a
  | succ n ih =>
    intro k t
    let d : ℤ := if k<0 then -1 else 1
    have u : (k-d).natAbs=n := by unfold d; split <;> omega
    have g : generator i k*x=generator i d*(generator i (k-d)*x) := by
      rw [show k-d= -d+k by omega]
      simp only [generator,zpow_add,zpow_neg]
      group
    have z := test k (by omega)
    rw [g] at z ⊢
    exact .cons (ih _ u) z rfl

theorem Lattice.readable (a : Lattice i k x) : Readable x := by
  induction a with
  | @start i k _ =>
    rw [← mul_one (generator i k)]
    apply Readable.one.powers
    intro l t; rw [mul_one]; exact first_pair i t
  | more a s e _ _ ih => exact ih.powers _ (fun _ => a.extra s e) _

theorem Lattice.decode (a : Lattice i k x) (b : Lattice j l y) (e : output x=output y) : x=y :=
  a.readable.decode b.readable e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
