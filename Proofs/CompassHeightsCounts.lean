import Proofs.CompassHeightsMonoid

/-! Multiplicity of each reflection in a word built out of pairs and cubes. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot ReflectionWords TurnCollection

variable {s : List Piece} {u v : List Bool}

theorem colors (d : Bool) (s : List Piece) :
    (route none (expand s)).count (some d) = (spine s).length + s.count (.loop d) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have he : finish none (emit b) = none := by
      cases b with
      | loop a | cross a => cases a <;> rfl
    rw [expand_cons,route_append,he,List.count_append,ih]
    cases b with
    | loop a | cross a =>
      cases d <;> cases a <;> simp [emit,route,next,spine] <;> omega

theorem color_limit (h : IdentityCycle (expand s)) (d : Bool) :
    14 ≤ (spine s).length + s.count (.loop d) := by
  have hh := rise_expand s
  rw [level h] at hh
  have he := (image_iff h.positive (by omega)).mpr h
  rw [← colors]
  exact reflection_count _ (List.isChain_append.mp (route_chain _ _)).1
    (by intro hz; have := congrArg List.length hz
        rw [route_length,List.length_nil] at this
        have := h.length; have := h.positive; omega) he _

theorem loop_count (u : List Bool) (d : Bool) : (pairs u).count (.loop d) = u.count d := by
  unfold pairs
  apply List.count_map_of_injective
  exact fun _ _ he => Piece.loop.inj he

theorem balance_pairs (u : List Bool) (s : List Piece) :
    (position (pairs u ++ s)).1 = (position s).1 + u.count true ∧
    (position (pairs u ++ s)).2.1 = (position s).2.1 + u.count false := by
  induction u with
  | nil => simp [pairs]
  | cons d u ih =>
    change (act (.loop d) (position (pairs u ++ s))).1 = _ ∧
      (act (.loop d) (position (pairs u ++ s))).2.1 = _
    cases d <;> simp [act,ih.1,ih.2,add_assoc]

theorem excursion_counts (h : IdentityCycle (expand (excursion u v))) :
    u.count true = v.count true + 2 ∧ v.count false = u.count false + 2 ∧
    7 ≤ u.count true ∧ 7 ≤ v.count false ∧ 12 ≤ u.length ∧ u.length = v.length := by
  have hu := balance_pairs u (.cross false :: pairs v)
  have hv := balance_pairs v []
  rw [List.append_nil,show position [] = (0,0,0) from rfl] at hv
  rw [show position (.cross false :: pairs v) = act (.cross false) (position (pairs v))
      from rfl] at hu
  have h0 := origin h
  change act (.cross true) (position (pairs u ++ .cross false :: pairs v)) = _ at h0
  have ha := color_limit h true
  have hb := color_limit h false
  rw [spine_excursion] at ha hb
  simp [act,excursion,loop_count] at h0 hu hv ha hb
  have := counts u
  have := counts v
  rw [h0.1,h0.2.1,hv.1,hv.2] at hu
  obtain ⟨hu₁,hu₂⟩ := hu
  omega

end
end Burau4.Compass.Heights
