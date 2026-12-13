import Proofs.CompassBeaconIsolate

/-! A third pole off the address line has a unique double-coset normal form. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y z g h u v : F2} {m n : ℤ}

theorem pair_trivial (s : X (square x)≠X (square y)) (e : X (pair x y g)=X 1) : g=1 := by
  apply free_pair s
  simpa only [MonoidHom.comp_apply,map_one] using rho_eq.mp e

theorem two_blocks (s : area x y z≠0) (p : m≠0)
    (e : X (pair x y g*square z^m*pair x y h)=X (square z^n)) :
    g=1 ∧ m=n ∧ h=1 := by
  obtain ⟨_,a⟩ := travel_pair x y g
  obtain ⟨_,b⟩ := travel_pair x y h
  have t := isolate_exponent s a b e
  have r := pair_trivial (area_sep s) (isolate_middle s a b p e)
  refine ⟨?_,t,r⟩
  rw [t,r,map_one,mul_one,rho_eq,map_mul,map_mul] at e
  apply pair_trivial (area_sep s)
  rw [rho_eq,map_one,map_one]
  exact mul_right_cancel (e.trans (one_mul _).symm)

def block (x y z g : F2) (m : ℤ) (h : F2) := pair x y g*square z^m*pair x y h

theorem block_unique (s : area x y z≠0) (p : m≠0)
    (e : X (block x y z g m h)=X (block x y z u n v)) :
    g=u ∧ m=n ∧ h=v := by
  have t : X (pair x y (u⁻¹*g)*square z^m*pair x y (h*v⁻¹))=X (square z^n) := by
    rw [map_mul,map_inv,map_mul (pair x y),map_inv,show
      (pair x y u)⁻¹*pair x y g*square z^m*(pair x y h*(pair x y v)⁻¹)=
        (pair x y u)⁻¹*block x y z g m h*(pair x y v)⁻¹ by simp only [block,mul_assoc]]
    rw [X_mul,X_mul,e,← X_mul,← X_mul]
    congr 1; unfold block; group
  obtain ⟨a,b,c⟩ := two_blocks s p t
  exact ⟨(inv_mul_eq_one.mp a).symm,b,mul_inv_eq_one.mp c⟩

theorem block_injective (s : area x y z≠0) :
    Function.Injective (fun w : F2 × {k : ℤ // k≠0} × F2 =>
      rho (foldFree (block x y z w.1 w.2.1 w.2.2))) := by
  rintro ⟨g,⟨m,p⟩,h⟩ ⟨u,⟨n,_⟩,v⟩ e
  obtain ⟨rfl,rfl,rfl⟩ := block_unique (g:=g) (h:=h) (u:=u) (v:=v) (n:=n) s p (rho_eq.mpr e)
  rfl

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
