import Proofs.CompassVertexReading

/-! Recover both vertex factors, every nested choice and both seed exponents. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

theorem read_core (l : List Bool) (j k : ℤ) :
    Read (core l j k) (l.length+1) (scale j k*(code j l).1) (scale j k*(code j l).2) := by
  obtain ⟨A,h,u,v⟩ := encoded l j k
  rw [← u,← v]
  exact h.read

theorem valid.nz {v : ℤ × ℤ} (h : valid v) : v.2 ≠ 0 := by
  obtain ⟨_,_,_,e⟩ := h
  omega

theorem recover {f g p q : F2} (hf : f ∈ H) (hg : g ∈ H) (hp : p ∈ H) (hq : q ∈ H)
    {l r : List Bool} {i j k t : ℤ} (hi : i ≠ 0) (hi' : i ≠ 1) (hk : k ≠ 0)
    (hj : j ≠ 0) (hj' : j ≠ 1) (ht : t ≠ 0)
    (he : rho (foldFree (f*core l i k*g)) = rho (foldFree (p*core r j t*q))) :
    f=p ∧ g=q ∧ l=r ∧ i=j ∧ k=t := by
  have a := scale_ne hi hi' hk
  have b := scale_ne hj hj' ht
  obtain ⟨h,u,v⟩ := (((read_core l i k).left hf).right hg).unique
    (mul_ne_zero a (code_valid _ _).nz) (((read_core r j t).left hp).right hq)
    (mul_ne_zero b (code_valid _ _).nz) (rho_eq.mpr he)
  obtain ⟨rfl,rfl,e⟩ := code_inj a (Nat.succ.inj h) u v
  obtain rfl : k=t := mul_right_cancel₀ hi
    (mul_right_cancel₀ (sub_ne_zero.mpr hi') (show k*i*(i-1) = t*i*(i-1) from e))
  have hall : ∀ u ∈ l.map color, OddIndex u := by
    intro w hw
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hw
    exact color_odd d
  obtain ⟨rfl,rfl⟩ := nest_unique hall hi hi' hk hf hg hp hq he
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩



/-- This family misses the entire vertex image, including the identity. -/
theorem excludes {f g p : F2} (hf : f ∈ H) (hg : g ∈ H) (hp : p ∈ H)
    {l : List F2} {j k : ℤ} (hl : ∀ u ∈ l, OddIndex u)
    (hj : j ≠ 0) (hj' : j ≠ 1) (hk : k ≠ 0) :
    rho (foldFree (f*nest l (generator j k)*g)) ≠ rho (foldFree p) := by
  intro he
  obtain ⟨A,h,b⟩ := leading_layer hl (gen_value _ _) (gen_distinct hj hj' hk)
  obtain ⟨y,z,_,hz,_,e⟩ := (h.read.left hf).right hg
  rw [rho_eq.mpr he,(vertex_of_mem hp).side.2] at hz
  have hu := (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ delta_ne)
  obtain ⟨s,u,v,hs,_,hv⟩ := b
  rw [hu,map_zero,hv] at e
  exact mul_ne_zero hs (show 2*v+1 ≠ 0 by omega) e.symm
end
end Burau4.Compass.Signal.Band.Spectrum
