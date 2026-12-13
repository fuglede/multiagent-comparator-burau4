import Proofs.CompassPoleHalfTurn

/-! A reflected pair cannot pass in any of the four external classes unless six divides the power. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem mark_ne {A B : Cusp.M} {u : F2} {m : ℤ} (h : mark A B) (hu : u ∈ H)
    (e : Index u m) : ¬ ∀ i, A i 0 = (Z u m * B) i 0 := by
  intro t
  have v := plane_data hu e
  have p := plane_even hu m
  have d {x y : Eis} (hx : (2:Eis) ∣ x) (hy : (4:Eis) ∣ y) : (8:Eis) ∣ x*y := by
    rw [show (8:Eis) = 2*4 by decide]; exact mul_dvd_mul hx hy
  simp only [mark,residues_iff,Int.cast_ofNat] at h
  obtain ⟨_,a,b,⟨c,f⟩|⟨c,f⟩⟩ := h
  · apply c
    rw [t,Matrix.mul_apply,Fin.sum_univ_three,v.side.1,zero_mul,zero_add]
    exact dvd_add (dvd_mul_of_dvd_right f _) (d p.1 b)
  · apply c
    rw [t,Matrix.mul_apply,Fin.sum_univ_three,v.side.2,zero_mul,zero_add]
    exact dvd_add (d p.2 a) (dvd_mul_of_dvd_right f _)

theorem mark_reject {x y u : F2} {m n : ℤ} (tx : Tag x m) (ty : Tag y n)
    (hx : external x m) (h : mark (Z x m) (Z y n)) (hu : u ∈ H) :
    ¬ accepts (vec (x⁻¹*u*y)) := by
  intro a
  obtain ⟨k,e⟩ := scalar (vertex_of_mem hu)
  rw [mul_assoc] at a
  have t := equal_column tx ((tag_vertex hu e).mul ty) a
    (h.1.trans (fixed_corner hu e y n).symm) hx
  rw [Z_mul] at t
  exact mark_ne h hu e t

theorem reflected_six {i k : ℤ} {u : F2} (hi : 2 ≤ i%6) (hu : u ∈ H)
    (a : accepts (vec (generator i k*u*generator (1-i) (-k)))) : k%6=0 := by
  have t := reflected_three hi hu a
  by_contra hk
  apply mark_reject (tag_gen _ _) (tag_gen _ _) (external_gen hi (by omega : (-k)%6≠0) _)
    (half_mark hi (by omega)) hu
  rwa [gen_inv,neg_neg]

theorem opposite_matrix {i j k : ℤ} {u : F2} (hi : 2 ≤ i%6) (hk : k%6≠0)
    (hu : u ∈ H) (a : accepts (vec (generator i k*u*generator j (-k)))) :
    j=i ∧ ∃ m : ℤ, X u 0 0 = T (-m) ∧ m%2=0 ∧ Z u m = 1 := by
  obtain ⟨_,_,f⟩ := inner_correct hu
  rcases pairing (by omega : k≠0) (bridge_test f a) with e|e
  · subst j
    exact ⟨rfl,matched_matrix hi hk hu a⟩
  · subst j
    exact (hk (reflected_six hi hu a)).elim

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
