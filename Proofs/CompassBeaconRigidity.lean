import Proofs.CompassBeaconConjugate

/-! Recognize single commutators inside a free pair and recover the lattice address. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {r : Bool → F2} {x y z g : F2}

theorem internal (s : Separated r) (e : X (word r g)=X (square z)) :
    Internal r (word r g) := by
  obtain ⟨_,_,_,a⟩ := build r g
  exact a.internal s e

theorem primitive (s : Separated r) (e : X (word r g)=X (square z)) :
    ∃ (d : Bool) (w : F2), g=w*FreeGroup.of d*w⁻¹ := by
  obtain ⟨d,w,t⟩ := internal s e
  refine ⟨d,w,s.injective ?_⟩
  have a : word r (FreeGroup.of d)=square (r d) := by simp [word]
  simp only [MonoidHom.comp_apply,map_mul,map_inv,a]
  simpa only [MonoidHom.comp_apply,map_mul,map_inv] using congrArg (rho.comp foldFree) t

theorem address_mul (x y : F2) : address (x*y)=address x+address y := by
  simp [address,Middle.index_mul]

theorem address_square (x : F2) : address (square x)=0 := by
  ext <;> simp [address,square,loop_word,Middle.indexB]

theorem address_word (r : Bool → F2) (g : F2) : address (word r g)=0 := by
  obtain ⟨_,_,_,a⟩ := build r g
  generalize word r g=t at *
  induction a with
  | start => simp [address,Middle.indexB]
  | @step i w k n b _ ih =>
    rw [address_mul,ih,add_zero]
    have h : address (square (r i)^k)=k • address (square (r i)) := by
      simp [address,Middle.indexB]
    rw [h,address_square,smul_zero]

theorem same_cell (s : Separated r) (e : X (word r g)=X (square z)) :
    ∃ d, address z=address (r d) := by
  obtain ⟨d,w,t⟩ := internal s e
  have a : X (square z)=X (square (word r w*r d)) := by
    rw [← e,t]
    congr 1; rw [square,square]; group
  have u : address z=address (word r w*r d) := Prod.ext (equal_other a) (equal_index a)
  exact ⟨d,by rw [u,address_mul,address_word,zero_add]⟩



variable {m : ℤ}

theorem internal_power (s : Separated r) (p : m≠0)
    (e : X (word r g)=X (square z^m)) : InternalPower r (word r g) m := by
  obtain ⟨_,_,_,a⟩ := build r g
  exact a.internal_power s p e

theorem square_mul (x y : F2) : square (x*y)=x*square y*x⁻¹ := by
  rw [square,square]; group

theorem same_power (p : m≠0) (e : X (x^m)=X (y^m)) : X x=X y := by
  have t := remove_power (f:=x) (g:=y) (x:=1) p (by rw [e,X_one,mul_one,one_mul])
  rwa [X_one,mul_one,one_mul] at t

/-- Detect a peripheral power in a two-generator subgroup, with a common witness
for the abstract conjugacy, the matrix root and the address. -/
theorem power_rigidity (s : Separated r) (p : m≠0)
    (e : X (word r g)=X (square z^m)) :
    ∃ (d : Bool) (w : F2), g=w*FreeGroup.of d^m*w⁻¹ ∧
      X (square z)=X (square (word r w*r d)) ∧ address z=address (r d) := by
  obtain ⟨d,w,t⟩ := internal_power s p e
  have u : g=w*FreeGroup.of d^m*w⁻¹ := by
    apply s.injective
    have a : word r (FreeGroup.of d)=square (r d) := by simp [word]
    simp only [MonoidHom.comp_apply,map_mul,map_inv,map_zpow,a]
    simpa only [MonoidHom.comp_apply,map_mul,map_inv,map_zpow] using
      congrArg (rho.comp foldFree) t
  have h : X (square z)=X (square (word r w*r d)) := by
    apply same_power p
    rw [← e,t,square_mul,conj_zpow]
  have v : address z=address (word r w*r d) := Prod.ext (equal_other h) (equal_index h)
  exact ⟨d,w,u,h,by rw [v,address_mul,address_word,zero_add]⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
