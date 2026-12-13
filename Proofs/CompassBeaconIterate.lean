import Proofs.CompassBeaconAdvance

/-! Two iterations of a power determine the first two coefficients after the first iteration. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y g z : F2} {v u : Vec} {k l m : ℤ}

def Recurs (g : F2) (k : ℤ) := ∀ (x : F2) (v : Vec),
    read x (X g *ᵥ X g *ᵥ v) =
      T (4*k)*read x (X g *ᵥ v) +
      (T (-2*k)*read x (X g *ᵥ v) + -(T (2*k)*read x v))

theorem power_recurrence (e : X g=X (square z^k)) : Recurs g k := by
  intro x v
  rw [e]
  change read x (act z k (act z k v))=T (4*k)*read x (act z k v) +
    (T (-2*k)*read x (act z k v) + -(T (2*k)*read x v))
  have a := scale z _ (-2) (rest_step z x) k v
  have b := scale z _ (-2) (rest_step z x) k (act z k v)
  have c := scale z _ 4 (read_step z) k v
  have d := scale z _ 4 (read_step z) k (act z k v)
  unfold rest at a b
  rw [show (2:ℤ)*k=4*k+ -2*k by omega,T_add]
  apply mul_left_cancel₀ (show Col.Peak base 1 from base_ends.hi).ne
  rw [d] at b
  rw [c] at a b
  linear_combination b - T (4*k)*a

theorem Track.peak (h : Track x y v l) : ∃ i, Col.Peak (read x v) i := by
  rcases h with ⟨_,⟨_,_,p,_⟩,_⟩ | j
  · exact ⟨_,p⟩
  obtain ⟨_,_,p⟩ := j.read_top
  exact ⟨_,leading_peak p⟩

theorem small_error {i j : ℤ} (a : Col.Peak (read x v) i) (b : Col.Peak (read x u) j)
    (t : i ≤ j) (p : 0 < k) :
    Col.Cap (T (-2*k)*read x u + -(T (2*k)*read x v)) (4*k+j-2) :=
  (b.shift _).cap.add (a.shift _).cap.neg (by omega) (by omega)



theorem Track.twice (e : Recurs g k) (p : 0 < k) (t : Track x y v 0)
    (a : Track x y (X g *ᵥ v) l) (b : Track x y (X g *ᵥ X g *ᵥ v) m)
    (u : height x y v ≤ height x y (X g *ᵥ v)) :
    height x y (X g *ᵥ X g *ᵥ v)=height x y (X g *ᵥ v)+8*k ∧ l=m := by
  obtain ⟨i,r⟩ := t.peak
  obtain ⟨j,s⟩ := a.peak
  rw [height,height,r.high_eq,s.high_eq] at u
  have c := small_error r s (by omega) p
  have q := (s.shift (4*k)).add c (by omega)
  rw [← e] at q
  refine ⟨by rw [height,height,q.high_eq,s.high_eq]; omega,?_⟩
  rcases a with ⟨w,_,rfl⟩|a
  · rcases b with ⟨_,_,rfl⟩|b
    · rfl
    exact False.elim (w.no_jet b)
  rcases b with ⟨w,_,_⟩|b
  · exact False.elim (w.no_jet a)
  obtain ⟨_,_,r'⟩ := a.read_top
  obtain ⟨_,_,s'⟩ := b.read_top
  have := s.unique (leading_peak r')
  have f := leading_add ((top_T (4*k)).mul r') c (by omega)
  rw [← e] at f
  simpa only [zero_add] using leading_unique f s'
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
