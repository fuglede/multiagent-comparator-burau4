import Proofs.CompassVertexParity

/-! No nontrivial vertex intersection at arbitrary commutator depth. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

def nest : List F2 → F2 → F2
  | [], x => x
  | u::l, x => bracket u (nest l x)

theorem leading_layer {l : List F2} {x : F2} (hl : ∀ u ∈ l, OddIndex u)
    (hx : V x = 1) (hd : Distinct (D x)) :
    ∃ A : Mat, Layer (nest l x) (l.length+1) A ∧ Distinct A := by
  induction l with
  | nil => exact ⟨_,layer_one hx,hd⟩
  | cons u l ih =>
    have hu := hl u (by simp)
    obtain ⟨A,h,b⟩ := ih (fun v hv => hl v (by simp [hv]))
    exact ⟨_,h.step (vertex_of_mem hu.1).base,hu.next b⟩

theorem no_intersection {l : List F2} {j k : ℤ} (hl : ∀ u ∈ l, OddIndex u)
    (hj : j ≠ 0) (hh : j ≠ 1) (hk : k ≠ 0) :
    ¬ Meets (nest l (generator j k)) := by
  obtain ⟨_,h,b⟩ := leading_layer hl (gen_value _ _) (gen_distinct hj hh hk)
  exact h.trivial b.ne

theorem unique_factors {x f g p q : F2} (hx : ¬ Meets x)
    (hf : f ∈ H) (hg : g ∈ H) (hp : p ∈ H) (hq : q ∈ H)
    (he : folded (f*x*g) = folded (p*x*q)) : f = p ∧ g = q := by
  simp only [map_mul] at he
  have a := H.mul_mem (H.inv_mem hp) hf
  have b := H.mul_mem hq (H.inv_mem hg)
  have h : Pair x (p⁻¹*f) (q*g⁻¹) := by
    rw [pair_iff a b,MulAut.conj_apply,map_mul,map_mul,map_inv,map_inv]
    rw [← mul_assoc,eq_mul_inv_iff_mul_eq,mul_assoc,inv_mul_eq_iff_eq_mul,
      ← mul_assoc,eq_mul_inv_iff_mul_eq]
    simpa only [mul_assoc] using he
  have e : f = p := by
    by_contra hn
    exact hx ⟨_,_,h,fun hu => hn (inv_mul_eq_one.mp hu).symm⟩
  rw [e] at he
  exact ⟨e,inj_H hg hq (mul_left_cancel he)⟩

theorem nest_unique {l : List F2} {j k : ℤ} (hl : ∀ u ∈ l, OddIndex u)
    (hj : j ≠ 0) (hh : j ≠ 1) (hk : k ≠ 0)
    {f g p q : F2} (hf : f ∈ H) (hg : g ∈ H) (hp : p ∈ H) (hq : q ∈ H)
    (he : rho (foldFree (f*nest l (generator j k)*g)) =
      rho (foldFree (p*nest l (generator j k)*q))) : f = p ∧ g = q :=
  unique_factors (no_intersection hl hj hh hk) hf hg hp hq (folded_eq.mp (rho_eq.mpr he))

end
end Burau4.Compass.Signal.Band.Spectrum
