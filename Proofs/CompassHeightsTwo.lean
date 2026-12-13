import Proofs.CompassHeightsCounts

/-! Separate the two-crossing case from higher numbers of crossings. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

variable {s : List Piece} {m : ℕ}

theorem pairs_append (u v : List Bool) : pairs (u++v) = pairs u ++ pairs v := by
  simp [pairs]

theorem spine_nil (h : spine s = []) : ∃ v, s = pairs v := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons b s ih =>
    cases b with
    | cross d => contradiction
    | loop d =>
      obtain ⟨v,rfl⟩ := ih h
      exact ⟨d::v,rfl⟩

theorem spine_cons {d : Bool} {v : List Bool} (h : spine s = d::v) :
    ∃ l r, s = pairs l ++ .cross d :: r ∧ spine r = v := by
  induction s with
  | nil => contradiction
  | cons b s ih =>
    cases b with
    | cross e =>
      obtain ⟨rfl,he⟩ := List.cons.inj h
      exact ⟨[],s,rfl,he⟩
    | loop e =>
      obtain ⟨l,r,rfl,he⟩ := ih h
      exact ⟨e::l,r,rfl,he⟩

theorem one_excursion (hs : spine s = [true,false])
    (h : IdentityCycle (expand s)) :
    ∃ u v, IdentityCycle (expand (excursion u v)) ∧
      (expand s).count false = u.length + v.length + 3 := by
  obtain ⟨l,r,rfl,hr⟩ := spine_cons hs
  obtain ⟨u,t,rfl,ht⟩ := spine_cons hr
  obtain ⟨w,rfl⟩ := spine_nil ht
  rw [expand_append] at h ⊢
  have he : expand (.cross true :: (pairs u ++ .cross false :: pairs w)) ++ expand (pairs l) =
      expand (excursion u (w++l)) := by
    simp [← expand_append,excursion,pairs_append]
  refine ⟨u,w++l,he ▸ h.turn List.isRotated_append,?_⟩
  rw [List.count_append,Nat.add_comm,← List.count_append,he,length_excursion]

theorem Shape.two (h : Shape m s) (h₂ : (spine s).length < 4) :
    m = 1 ∧ spine s = [true,false] := by
  have hm := h.bound
  have := h.positive
  have hz := h.level
  have hb := h.floor
  have hh := Compass.counts (spine s)
  unfold rise at hz
  have hl : (spine s).length = 2 := by omega
  refine ⟨by omega,?_⟩
  generalize spine s = w at hl hz hb ⊢
  obtain ⟨d,e,rfl⟩ := List.length_eq_two.mp hl
  cases d <;> cases e <;> simp [band_cons] at hb hz ⊢

theorem Shape.two_bound (h : Shape m s) (h₂ : (spine s).length < 4)
    (hi : IdentityCycle (expand s)) :
    27 ≤ (expand s).count false ∧ Odd ((expand s).count false) := by
  obtain ⟨u,v,hu,he⟩ := one_excursion (h.two h₂).2 hi
  obtain ⟨_,_,_,_,hl,hv⟩ := excursion_counts hu
  exact ⟨by omega,⟨u.length+1,by omega⟩⟩


theorem free_iff_two :
    Function.Injective positive ↔
      ∀ s, spine s = [true,false] → ¬ IdentityCycle (expand s) := by
  rw [free_iff_excursions]
  refine ⟨fun h s hs hi => ?_,fun h u v => h _ (spine_excursion u v)⟩
  obtain ⟨u,v,hu,_⟩ := one_excursion hs hi
  exact h u v hu

theorem faithful_iff_height :
    Function.Injective rho ↔ Function.Injective positive ∧
      ∀ m s, Shape m s → 4 ≤ (spine s).length →
        (∀ d, 14 ≤ (spine s).length + s.count (.loop d)) →
        trace (pencil (expand s)) ≠ 3*X^((expand s).count false) := by
  constructor
  · intro hf
    refine ⟨free_iff_excursions.mpr (fun u v hi => ?_),
      fun m s h _ _ => faithful_iff_shape.mp hf m s h⟩
    exact faithful_iff_equal.mp hf _ hi.minimum _ hi.equal rfl
      ((balanced_trace_iff hi.positive hi.equal).mpr hi)
  · rintro ⟨hi,ht⟩
    apply faithful_iff_shape.mpr
    intro m s h he
    have hu := (balanced_trace_iff (by have := h.size; omega) h.counts).mp he
    by_cases h₂ : (spine s).length < 4
    · exact free_iff_two.mp hi s (h.two h₂).2 hu
    · exact ht m s h (by omega) (color_limit hu) he
end
end Burau4.Compass.Heights
