import Proofs.CompassPoleInsert

/-! Bound the leading outside power even with an unknown intervening word in the vertex group. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def fromKey (b : ℤ) := [b+1,-b]

def headLevels (p : ℤ) (t : Data) :=
  if t.c = 0 then
    fromKey (p/(t.q-t.p)) ++ fromKey (p/ -(t.q-t.p)) ++
    fromKey (p/(t.q+t.p)) ++ fromKey (p/ -(t.q+t.p))
  else [t.c,t.c+1,-t.c,-t.c+1]

def heads (w : Walk) : List (ℤ × ℤ) :=
  liftIndices (-(accumulate w).p) (headLevels (-(accumulate w).p) (collectData w))

theorem head_count (w : Walk) : (heads w).length ≤ 8 := by
  simp only [heads,liftIndices,List.length_map,headLevels]
  split <;> simp [fromKey]

theorem key_of_product {p a i : ℤ} (hp : p ≠ 0) (h : p = a*key i) :
    i ∈ fromKey (p/a) := by
  have ha : a ≠ 0 := by intro e; rw [e,zero_mul] at h; contradiction
  rw [fromKey,h,Int.mul_ediv_cancel_left _ ha,key_eq]
  split <;> simp

theorem leading_even {i k e M b p : ℤ} {t : Data}
    (ht : t.e=1 ∨ t.e= -1) (he : e=1 ∨ e= -1)
    (hk : parity k=1) (hp : k*penalty i=p) (hn : p ≠ 0)
    (h : viable (join (join (datum i k) (insideData e M b)) t)) : i ∈ headLevels p t := by
  obtain ⟨u,v⟩ := h
  simp [join,datum,block,insideData,hk] at u
  simp [join,datum,block,insideData,hk,u] at v
  rw [convert_penalty] at hp
  rw [headLevels,ite_eq_left u]
  have hq : p = (t.q-t.p)*key i ∨ p = -(t.q-t.p)*key i ∨
      p = (t.q+t.p)*key i ∨ p = -(t.q+t.p)*key i := by
    rcases v with v|v <;> rcases ht with f|f <;> rcases he with g|g <;> rw [f,g] at v
    all_goals first
      | (left; linear_combination -hp + key i*v)
      | (left; linear_combination -hp - key i*v)
      | (right; left; linear_combination -hp + key i*v)
      | (right; left; linear_combination -hp - key i*v)
      | (right; right; left; linear_combination -hp + key i*v)
      | (right; right; left; linear_combination -hp - key i*v)
      | (right; right; right; linear_combination -hp + key i*v)
      | (right; right; right; linear_combination -hp - key i*v)
  simp only [List.mem_append]
  rcases hq with a|a|a|a
  · exact .inl (.inl (.inl (key_of_product hn a)))
  · exact .inl (.inl (.inr (key_of_product hn a)))
  · exact .inl (.inr (key_of_product hn a))
  · exact .inr (key_of_product hn a)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
