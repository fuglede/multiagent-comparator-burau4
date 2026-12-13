import Proofs.CompassLeadingCopy

/-! An alternative first sign with increasing height forces a repetition of the recorded pair. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}

theorem alternative (a : succeeds b (p::v)=true) (c : height b w<height b (q::w))
    (e : output (Y (p::v))=output (Y (q::w))) (n : p≠q) :
    saved b p v=some (topPair b (p::v)) := by
  have t : p.2≠q.2 := fun s => n (same_sign_level (rises a).le c.le s e)
  have f : (Parity.opposite q).2=p.2 := by
    cases u : p.2 <;> cases z : q.2 <;> simp [Parity.opposite,u,z] at t ⊢
  have g : height b (Parity.opposite q::p::v)<height b (p::v) := by
    rw [rival_height e,same_height e]; exact c
  have l := drop_iff.mp g
  rw [straight_input f] at l
  exact ((copy_pair a).shift (Parity.orient b (disp (Parity.opposite q) p))).forced (save l)

def distinct (b : Bool) (w : Walk) := succeeds b w=true ∧
  ∀ u p v, w=u++p::v → saved b p v ≠ some (topPair b (p::v))

theorem distinct.tail (a : distinct b (p::v)) : distinct b v :=
  ⟨succeeds_tail a.1,fun u q w e => a.2 (p::u) q w (congrArg (p :: ·) e)⟩

theorem above_empty (a : succeeds b (p::v)=true) : height b []<height b (p::v) := by
  induction v generalizing p with
  | nil => exact rises a
  | cons q v ih => exact lt_trans (ih (succeeds_tail a)) (rises a)



theorem distinct.unique (a : distinct b v) (c : succeeds b w=true)
    (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons q w => exact ((above_empty c).ne (same_height e b)).elim
  | cons p v ih =>
    cases w with
    | nil => exact ((above_empty a.1).ne (same_height e.symm b)).elim
    | cons q w =>
      have t : p=q := by
        by_contra n
        exact a.2 [] p v rfl (alternative a.1 (rises c) e n)
      subst q
      obtain ⟨i,d⟩ := p
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih a.tail (succeeds_tail c) (output_cancel _ e))

open NormalizedReflectionFrame

theorem distinct.end_unique {m n : ℤ} (a : distinct b v) (c : succeeds b w=true)
    (e : rho (foldFree (Y v*crossGen^m))=rho (foldFree (Y w*crossGen^n))) :
    v=w ∧ m=n := by
  have t := output_equal e
  rw [output_end,output_end] at t
  obtain rfl := a.unique c t
  rw [map_mul,map_mul,map_mul,map_mul,mul_right_inj] at e
  exact ⟨rfl,Gate.same_power (congrArg value (rho_eq.mpr e))⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
