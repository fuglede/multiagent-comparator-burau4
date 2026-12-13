import Proofs.CompassCorner
import Proofs.CompassCoefficient
import Proofs.CompassSlope
import Proofs.CompassStretches

/-! A zero corner produces an explicit braid through the established
reflection decoder. It suffices to study words with a repeated part
and the necessary conditions below. -/
namespace Burau4.Compass
open ReflectionWords NormalizedReflectionFrame
noncomputable section

def witness (l : List Bool) : Braid :=
  foldFree (decodedSquare (route (some true) (loop l)))

theorem witness_spec {l : List Bool} (h : pencil l 0 0 = 0) :
    witness l ≠ 1 ∧ rho (witness l) = 1 := by
  have he := (power_iff (some true) (loop_closed l) 2).mpr ((loop_square_iff l).mpr h).eq
  obtain ⟨hr,_,hcy⟩ := List.isChain_append.mp (route_chain (some true) (loop l))
  have hh : (route (some true) (loop l)).head? = [finish (some true) (loop l)].head? := by
    rw [loop_route,(closed_iff _ _).mp (loop_closed l)]
    cases l <;> rfl
  have hn := decodedSquare_ne_one _ hr (by rw [hh]; exact hcy)
    (by rw [route_length,loop_length]; omega)
  exact ⟨fun e => hn (foldFree_injective (e.trans (map_one foldFree).symm)),
    (rho_eq_one_iff _).mpr ((decodedSquare_eval _).trans he)⟩

structure OpenTests (l : List Bool) : Prop where
  length : 11 ≤ l.length
  endpoint : target l ≠ some true
  loop_test : Candidate (loop l)
  tiles : ∀ b n, encodeTiles b ++ block n = l → ¬ detects b n
  runs : ∀ p r i k, p ++ List.replicate (i+3*k) false ++ r = l →
    (k : ℤ) = -slope (vary p r i) * Polynomial.eval (-1) (response p r)

theorem open_tests {l : List Bool} (h : pencil l 0 0 = 0) : OpenTests l := by
  refine ⟨corner_length h,target_ne h,loop_candidate h,?_,?_⟩
  · rintro b n rfl ht
    exact detected ht h
  · rintro p r i k rfl
    exact run_forced h

def Remaining (l : List Bool) : Prop := OpenTests l ∧ OpenTests (flip l)

theorem remaining {l : List Bool} (h : pencil l 0 0 = 0) : Remaining l :=
  ⟨open_tests h,open_tests ((flip_corner l).mpr h)⟩

theorem faithful_iff_remaining :
    Faithful ↔ ∀ (s : List Bool) (d : Bool), Candidate (s++[d]) →
      Remaining ((s++[d])++s) → pencil ((s++[d])++s) 0 0 ≠ 0 := by
  refine ⟨fun hf _ _ _ _ => corner_ne hf _,fun h => faithful_iff_candidates.mpr ?_⟩
  intro l hl he
  induction l using List.reverseRecOn with
  | nil => have := hl.2.1; simp at this
  | append_singleton s d =>
    have hz : pencil ((s++[d])++s) 0 0 = 0 := by
      apply corner_zero_of_scalar (d := d) (a := high (s++[d]) * 2)
      rw [List.append_assoc (s++[d]),pencil_append,← pow_two,he]
    exact h s d hl (remaining hz) hz

end
end Burau4.Compass
