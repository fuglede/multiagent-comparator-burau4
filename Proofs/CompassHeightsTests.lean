import Proofs.CompassHeightsEdges

/-! Explicit tests for each side of the crossing dichotomy. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

structure Candidate (m : ℕ) (s : List Piece) : Prop extends Shape m s where
  loops : ∀ d, 2 ≤ s.count (.loop d)
  colors : ∀ d, 14 ≤ (spine s).length + s.count (.loop d)
  many : 22 ≤ (expand s).count false
  six : m = 1 → 7*(spine s).count false ≤ (expand s).count false ∧
    25 ≤ (expand s).count false
  two : (spine s).count false = 1 → 27 ≤ (expand s).count false

theorem Tight.candidate {s : List Piece} {n : ℕ} (h : Tight n 1 (expand s)) :
    Candidate (n/3) s := by
  refine ⟨h.shape,h.both,color_limit h.toIdentityCycle,h.limits.2.2.2,?_,?_⟩
  · intro hn
    have hh := h.shape
    rw [hn] at hh
    have hh' := hh.width_five h.toIdentityCycle
    exact ⟨hh'.1,hh'.2.2.2⟩
  · intro he
    have := h.shape.spine_length
    exact (h.shape.two_bound (by omega) h.toIdentityCycle).1

def CollisionTest :=
  ∀ u v : List Bool, u.length = v.length → 12 ≤ u.length →
    u.count true = v.count true + 2 → v.count false = u.count false + 2 →
    7 ≤ u.count true → 7 ≤ v.count false →
    positive (true :: v ++ [true]) ≠ positive (false :: u.reverse ++ [false])

theorem free_iff_test : Function.Injective positive ↔ CollisionTest := by
  rw [free_iff_excursions]
  constructor
  · intro h u v _ _ _ _ _ _ he
    exact h u v ((excursion_iff _ _).mpr he)
  · intro h u v hi
    obtain ⟨ha,hb,hc,hd,hl,he⟩ := excursion_counts hi
    exact h u v he hl ha hb hc hd ((excursion_iff u v).mp hi)

theorem faithful_iff_tests :
    Function.Injective rho ↔ CollisionTest ∧
      ∀ m s, Candidate m s → 2 ≤ (spine s).count false →
        trace (pencil (expand s)) ≠ 3*X^((expand s).count false) := by
  constructor
  · intro hf
    exact ⟨free_iff_test.mp (faithful_iff_height.mp hf).1,
      fun m s h _ => faithful_iff_shape.mp hf m s h.toShape⟩
  · rintro ⟨hc,ht⟩
    by_contra hf
    obtain ⟨n,s,hs⟩ := failure_packed hf
    by_cases h : 2 ≤ (spine s).count false
    · exact ht _ _ hs.candidate h ((balanced_trace_iff hs.positive hs.equal).mpr hs.toIdentityCycle)
    · have := hs.shape.spine_length
      exact free_iff_two.mp (free_iff_test.mpr hc) _ (hs.shape.two (by omega)).2 hs.toIdentityCycle

theorem collision_decode {u v : List Bool}
    (h : positive (true :: v ++ [true]) = positive (false :: u.reverse ++ [false])) :
    decode (expand (excursion u v)) ≠ 1 ∧ rho (decode (expand (excursion u v))) = 1 := by
  have hi := (excursion_iff _ _).mpr h
  exact equal_decode hi.positive hi.equal rfl ((balanced_trace_iff hi.positive hi.equal).mpr hi)

end
end Burau4.Compass.Heights
