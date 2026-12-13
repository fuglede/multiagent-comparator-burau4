import Proofs.CompassBeaconIterate

/-! No nonempty alternating circuit has the matrix of a nonzero peripheral power. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {r : Bool → F2} {i j : Bool} {g z : F2} {k l : ℤ} {n : ℕ} {v : Vec}

theorem Chain.track (a : Chain r i j g n) (t : Track (r i) (r (!i)) v l) :
    ∃ k m, Weight g k ∧ Track (r j) (r (!j)) (X g *ᵥ v) m ∧
      Rise (height (r i) (r (!i)) v) (height (r j) (r (!j)) (X g *ᵥ v)) l m k n := by
  induction a with
  | start =>
    rw [X_one,one_mulVec]
    exact ⟨0,l,weight_one,t,by omega,by omega,by omega⟩
  | @step j g k n a u ih =>
    obtain ⟨_,_,w,h,p⟩ := ih
    obtain ⟨_,a',b'⟩ := h.move u
    rw [Bool.not_not,X_mul,← mulVec_mulVec]
    exact ⟨_,_,(weight_power _ _).mul w,a',p.trans b'⟩

theorem Chain.no_recursion (a : Chain r i i g n) (s : Separated r) (p : 0 < k)
    (wgt : Weight g k) (e : Recurs g k) : False := by
  have t := Track.start (s i)
  obtain ⟨_,_,w,h,b⟩ := a.track t
  obtain ⟨_,_,q,f,c⟩ := a.track h
  have u := q.unique wgt rfl
  have := b.height
  obtain ⟨r',y⟩ := Track.twice e p t h f (by omega)
  have := c.strict (by omega)
  have nil : n=0 := by omega
  subst n
  cases a
  have := weight_one.unique wgt rfl
  omega

theorem Chain.positive (a : Chain r i i g n) (s : Separated r) (p : 0 < k)
    (e : X g=X (square z^k)) : False := by
  have w : Weight g k := by
    unfold Weight
    rw [V,D,e]
    exact weight_power z k
  exact a.no_recursion s p w (power_recurrence e)

theorem Chain.prepend (a : Chain r i j g n) (u : k≠0) :
    Chain r (!i) j (g*square (r (!i))^k) (n+1) := by
  induction a with
  | start =>
    rw [one_mul]
    simpa only [Bool.not_not,mul_one] using (Chain.start (r:=r) (!i)).step u
  | step _ v ih =>
    rw [mul_assoc]
    exact ih.step v

theorem Chain.reverse (a : Chain r i j g n) : Chain r (!j) (!i) g⁻¹ n := by
  induction a with
  | start => rw [inv_one]; exact .start _
  | step _ v ih =>
    rw [_root_.mul_inv_rev,← zpow_neg]
    simpa only [Bool.not_not] using ih.prepend (neg_ne_zero.mpr v)

theorem Chain.excludes (a : Chain r i i g n) (s : Separated r) (p : k≠0)
    (e : X g=X (square z^k)) : False := by
  by_cases u : 0 < k
  · exact a.positive s u e
  apply a.reverse.positive (z:=z) (k:= -k) s (by omega)
  rw [zpow_neg,rho_eq,map_inv,map_inv,map_inv,map_inv,rho_eq.mp e]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
