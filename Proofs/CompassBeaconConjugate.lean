import Proofs.CompassBeaconExclude

/-! A product representing a nonzero square power is conjugate to that power inside the pair. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {r : Bool → F2} {i j : Bool} {g z : F2} {k m : ℤ} {n : ℕ}

def InternalPower (r : Bool → F2) (g : F2) (m : ℤ) :=
  ∃ (d : Bool) (w : F2), g=word r w*square (r d)^m*(word r w)⁻¹

theorem InternalPower.undo (h : InternalPower r (square (r i)^k*g*(square (r i)^k)⁻¹) m) :
    InternalPower r g m := by
  obtain ⟨d,w,t⟩ := h
  refine ⟨d,(FreeGroup.of i^k)⁻¹*w,?_⟩
  have e : word r (FreeGroup.of i^k)=square (r i)^k := by
    rw [map_zpow,word,FreeGroup.lift_apply_of]
  rw [map_mul,map_inv,e,_root_.mul_inv_rev,inv_inv,mul_assoc _ (word r w),
      mul_assoc,← mul_assoc (word r w*square (r d)^m),← t]
  group

theorem conjugate_power_eq (e : X g=X (square z^m)) (l : F2) :
    X (l*g*l⁻¹)=X (square (l*z)^m) := by
  rw [X_mul,X_mul,e,← X_mul,← X_mul]
  congr 1
  rw [← conj_zpow]
  congr 1; rw [square,square]; group

theorem Chain.reduce (A : F2 → Prop)
    (conj : ∀ {g}, A g → ∀ u {l}, Weight u l → A (u*g*u⁻¹))
    (wt : ∀ {g}, A g → Weight g m)
    (exclude : ∀ {i g n}, Chain r i i g n → A g → False)
    (a : Chain r i j g n) (e : A g) : InternalPower r g m := by
  induction n using Nat.strong_induction_on generalizing g i j with
  | ind n ih =>
    cases a with
    | start => exact False.elim (exclude (Chain.start i) e)
    | @step j g k n b u =>
      have t : i=j := by
        by_contra v
        have w : (!j)=i := by cases i <;> cases j <;> simp_all
        have q := b.step u
        rw [w] at q
        exact exclude q e
      subst j
      cases n with
      | zero =>
        cases b
        rw [mul_one] at e ⊢
        have l := (weight_power _ _).unique (wt e) rfl
        rw [l]
        exact ⟨i,1,by simp⟩
      | succ n =>
        obtain ⟨l,w,f,rfl,a⟩ := b.first
        apply InternalPower.undo (i:=i) (k:=l)
        have t := conj e (square (r i)^l) (weight_power _ _)
        rw [← mul_assoc _ w,← mul_assoc,mul_inv_cancel_right,← mul_assoc,← zpow_add] at t ⊢
        by_cases c : l+k=0
        · rw [c,zpow_zero,one_mul] at t ⊢
          exact ih n (by omega) a t
        exact ih (n+1) (by omega) (a.step c) t

theorem Chain.internal_power (s : Separated r) (p : m≠0) (a : Chain r i j g n) (e : X g=X (square z^m)) :
    InternalPower r g m := by
  apply a.reduce (fun h => ∃ u, X h=X (square u^m)) _ _ _ ⟨z,e⟩
  · rintro h ⟨u,t⟩ v _ _
    exact ⟨_,conjugate_power_eq t v⟩
  · rintro h ⟨u,t⟩
    unfold Weight
    rw [V,D,t]
    exact weight_power _ _
  rintro i h n q ⟨u,t⟩
  exact q.excludes s p t

def Internal (r : Bool → F2) (g : F2) :=
  ∃ (d : Bool) (w : F2), g=word r w*square (r d)*(word r w)⁻¹

theorem Internal.undo (h : Internal r (square (r i)^k*g*(square (r i)^k)⁻¹)) :
    Internal r g := by
  have t : InternalPower r (square (r i)^k*g*(square (r i)^k)⁻¹) 1 := by
    simpa only [Internal,InternalPower,zpow_one] using h
  simpa only [Internal,InternalPower,zpow_one] using t.undo

theorem conjugate_eq (e : X g=X (square z)) (l : F2) :
    X (l*g*l⁻¹)=X (square (l*z)) := by
  simpa only [zpow_one] using conjugate_power_eq (m:=1) (by rwa [zpow_one]) l (g:=g) (z:=z)

theorem Chain.internal (s : Separated r) (a : Chain r i j g n) (e : X g=X (square z)) :
    Internal r g := by
  simpa only [Internal,InternalPower,zpow_one] using
    a.internal_power s (m:=1) (z:=z) (by decide) (by rwa [zpow_one])
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
