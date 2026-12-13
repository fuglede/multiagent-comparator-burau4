import Proofs.CompassBeaconEigen

/-! Recognize powers inside a pair solely by the rank of the normalized displacement. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {r : Bool → F2} {i j : Bool} {x y g : F2} {k : ℤ} {n : ℕ}

theorem Chain.thin_excludes (a : Chain r i i g n) (s : Separated r) (p : k≠0)
    (w : Weight g k) (t : Thin g k) : False := by
  by_cases z : 0 < k
  · exact a.no_recursion s z w t.recurs
  exact a.reverse.no_recursion s (by omega) w.inv t.inv.recurs

theorem Chain.classify (a : Chain r i j g n) (s : Separated r) (p : k≠0)
    (w : Weight g k) (t : Thin g k) : InternalPower r g k := by
  apply a.reduce (fun u => Weight u k ∧ Thin u k) _ _ _ ⟨w,t⟩
  · rintro u ⟨l,h⟩ v b z
    have e := (z.mul l).mul z.inv
    rw [show b+k+ -b=k by omega] at e
    exact ⟨e,h.conj v⟩
  · exact fun a => a.1
  exact fun q h => q.thin_excludes s p h.1 h.2

theorem thin_word (s : Separated r) (w : Weight (word r g) k) (t : Thin (word r g) k) :
    ∃ z, X (word r g)=X (square z^k) := by
  by_cases p : k=0
  · subst k
    exact ⟨1,by rw [zpow_zero,t.zero]⟩
  obtain ⟨_,_,_,a⟩ := build r g
  obtain ⟨d,v,e⟩ := a.classify s p w t
  exact ⟨word r v*r d,by rw [square_mul,conj_zpow,e]⟩

theorem thin_pair (s : X (square x)≠X (square y)) (w : Weight (pair x y g) k)
    (t : Thin (pair x y g) k) : ∃ z, X (pair x y g)=X (square z^k) := by
  apply thin_word _ w t
  intro d
  cases d
  · exact s
  exact s.symm



theorem power_thin (x : F2) (k : ℤ) : Thin (square x^k) k :=
  ⟨_,base_ne,point x,fun v => ⟨_,slide_power x k v⟩⟩

theorem rank_iff (s : X (square x)≠X (square y)) (w : Weight (pair x y g) k) :
    Thin (pair x y g) k ↔ ∃ z, X (pair x y g)=X (square z^k) := by
  refine ⟨thin_pair s w,?_⟩
  rintro ⟨z,e⟩
  unfold Thin move
  rw [e]
  exact power_thin z k
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
