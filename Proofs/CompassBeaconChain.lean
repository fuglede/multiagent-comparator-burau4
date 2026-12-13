import Proofs.CompassBeaconWeight

/-! Signed alternating powers along an oriented pair, recorded in action order. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

inductive Chain (r : Bool → F2) : Bool → Bool → F2 → ℕ → Prop where
  | start (i : Bool) : Chain r i i 1 0
  | step {i j : Bool} {g : F2} {k : ℤ} {n : ℕ} (a : Chain r i j g n) (u : k≠0) :
      Chain r i (!j) (square (r j)^k*g) (n+1)

variable {r : Bool → F2} {i j : Bool} {g z : F2} {k : ℤ} {n : ℕ}

theorem Chain.gain (a : Chain r i j g n) (s : Separated r) :
    ∃ p l : ℤ, Gain (r i) (r (!i)) (r j) (r (!j)) g p ∧ Weight g l ∧ 3*(l+n)≤p := by
  induction a with
  | start => exact ⟨0,0,gain_one _ _,weight_one,by simp⟩
  | @step j g k n a u ih =>
    obtain ⟨p,l,f,v,h⟩ := ih
    obtain ⟨_,_,_,e⟩ := edge (s j)
    rw [Bool.not_not]
    refine ⟨_,_,f.mul (e.gain u),(weight_power _ _).mul v,?_⟩
    unfold cost
    split <;> omega

theorem Chain.circuit (a : Chain r i i g n) (s : Separated r)
    (e : X g=X (square z)) : False := by
  obtain ⟨p,l,f,v,h⟩ := a.gain s
  have t := v.unique (square_weight z) e
  have b : X g⁻¹=X (square z)⁻¹ := by
    rw [rho_eq,map_inv,map_inv,map_inv,map_inv,rho_eq.mp e]
  have q : Quadratic g 4 (-2) := by
    rw [Quadratic,e,b]; exact quadratic_square z
  have m := f.ceiling q (s i)
  have w : n≤1 := by omega
  have parity {i j : Bool} {g : F2} {n : ℕ} (a : Chain r i j g n) : n=1 → i≠j := by
    intro u
    subst n
    cases a with
    | step b u => cases b; cases i <;> decide
  have nil {i j : Bool} {g : F2} {n : ℕ} (a : Chain r i j g n) : n=0 → g=1 := by
    cases a <;> simp
  have u := parity a
  have v := nil a (by by_contra z; exact u (by omega) rfl)
  rw [v] at e
  have := weight_one.unique (square_weight z) e
  omega

theorem Chain.first (a : Chain r i j g (n+1)) :
    ∃ (k : ℤ) (w : F2), k≠0 ∧ g=w*square (r i)^k ∧ Chain r (!i) j w n := by
  induction n generalizing g j with
  | zero =>
    cases a with
    | step b u =>
      cases b
      exact ⟨_,1,u,by rw [mul_one,one_mul],.start _⟩
  | succ n ih =>
    cases a with
    | step b u =>
      obtain ⟨k,w,z,rfl,t⟩ := ih b
      exact ⟨k,_,z,(mul_assoc _ w _).symm,t.step u⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
