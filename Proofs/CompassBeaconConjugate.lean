import Proofs.CompassBeaconNormal

/-! A product representing a single square is conjugate to a generator inside the pair. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {r : Bool → F2} {i j : Bool} {g z : F2} {k : ℤ} {n : ℕ}

def Internal (r : Bool → F2) (g : F2) :=
  ∃ (d : Bool) (w : F2), g=word r w*square (r d)*(word r w)⁻¹

theorem Internal.undo (h : Internal r (square (r i)^k*g*(square (r i)^k)⁻¹)) :
    Internal r g := by
  obtain ⟨d,w,t⟩ := h
  refine ⟨d,(FreeGroup.of i^k)⁻¹*w,?_⟩
  have e : word r (FreeGroup.of i^k)=square (r i)^k := by
    rw [map_zpow,word,FreeGroup.lift_apply_of]
  rw [map_mul,map_inv,e,_root_.mul_inv_rev,inv_inv,mul_assoc _ (word r w),
      mul_assoc,← mul_assoc (word r w*square (r d)),← t]
  group

theorem conjugate_eq (e : X g=X (square z)) (l : F2) :
    X (l*g*l⁻¹)=X (square (l*z)) := by
  rw [X_mul,X_mul,e,← X_mul,← X_mul]
  congr 1; rw [square,square]; group

theorem Chain.internal (s : Separated r) (a : Chain r i j g n) (e : X g=X (square z)) :
    Internal r g := by
  induction n using Nat.strong_induction_on generalizing g i j z with
  | ind n ih =>
    cases a with
    | start => exact False.elim ((Chain.start i).circuit s e)
    | @step j g k n b u =>
      have t : i=j := by
        by_contra v
        have w : (!j)=i := by cases i <;> cases j <;> simp_all
        have q := b.step u
        rw [w] at q
        exact q.circuit s e
      subst j
      cases n with
      | zero =>
        cases b
        rw [mul_one] at e ⊢
        have l := (weight_power _ _).unique (square_weight z) e
        rw [l,zpow_one]
        exact ⟨i,1,by simp⟩
      | succ n =>
        obtain ⟨l,w,f,rfl,a⟩ := b.first
        apply Internal.undo (i:=i) (k:=l)
        have t := conjugate_eq e (square (r i)^l)
        rw [← mul_assoc _ w,← mul_assoc,mul_inv_cancel_right,← mul_assoc,← zpow_add] at t ⊢
        by_cases c : l+k=0
        · rw [c,zpow_zero,one_mul] at t ⊢
          exact ih n (by omega) a t
        exact ih (n+1) (by omega) (a.step c) t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
