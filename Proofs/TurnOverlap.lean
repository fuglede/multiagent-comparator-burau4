import Proofs.TurnMeeting
import Proofs.TurnSteps

/-! Successful scans can overlap on at most one turn. That turn
must be a singleton and both scans must lose exactly one degree. -/
namespace Burau4.TurnCollection.Interior
variable {p q : List (List ℤ)} {w a b c d e : List ℤ} {x y : Summary}

private theorem reverse_end (a : List ℤ) : (profile a.reverse).j = (profile a).i := by
  have hh := back_diff [] a
  simpa [difference,profile] using hh

theorem recover_tail (hh : recover (sites (a::b::c::p)) = some x) :
    ∃ y, recover (sites (b::c::p)) = some y ∧ step (site a b c) y = some x := by
  rw [sites,recover_cons] at hh
  exact Option.bind_eq_some_iff.mp hh

theorem Meets.advance (h : Meets a b c x)
    (hy : step (site a.reverse b c) x = some y) :
    x.det ≠ none ∧ y.diff = -1 ∧ y.det = none ∧ y.synced = false := by
  obtain ⟨hg,hs⟩ := h
  have ht : leadAt (site a.reverse b c)
      ((site a.reverse b c).gap + x.diff) x.lead x.prev = 0 := by
    unfold seam at hg
    simp [leadAt,site,reverse_end,hg,hs]
  simp only [step,ht,↓reduceIte] at hy
  cases hd : x.det with
  | none => simp [hd] at hy
  | some r =>
    simp only [hd,bind,Option.bind] at hy
    split at hy
    · contradiction
    · obtain rfl := Option.some.inj hy
      exact ⟨by simp,rfl,rfl,rfl⟩

theorem Joint.overlap (h : Joint (b::c::p) (a::d::e::q) w)
    (hx : recover (sites (a.reverse::b::c::p)) = some x)
    (hy : recover (sites (a::d::e::q)) = some y) :
    a.length = 1 ∧ (profile b).i = (profile d).i ∧
    x.diff = -1 ∧ y.diff = -1 ∧ x.det = none ∧ y.det = none := by
  obtain ⟨u,hu,hx'⟩ := recover_tail hx
  obtain ⟨v,hv,hy'⟩ := recover_tail hy
  have h₁ := h.meet hu hy
  have h₂ := h.shift.meet hx hv
  obtain ⟨_,hd,hx0,_⟩ := h₁.1.advance hx'
  obtain ⟨_,hd',hy0,_⟩ := h₂.2.advance (by simpa using hy' : step
    (site a.reverse.reverse d e) v = some y)
  have he := h₁.2.1
  have hf := h₂.1.1
  unfold seam at he hf
  have hl := length_le a
  have hr := length_le a.reverse
  rw [List.length_reverse] at hr
  have hp := List.length_pos_iff.mpr (h.right a (by simp)).1
  exact ⟨by omega,by omega,hd,hd',hx0,hy0⟩

theorem Joint.no_double {f : List ℤ} (h : Joint (b::c::p) (a::d::e::f::q) w)
    (hx : recover (sites (d.reverse::a.reverse::b::c::p)) = some x)
    (hy : recover (sites (a::d::e::f::q)) = some y) : False := by
  obtain ⟨u,hu,hx'⟩ := recover_tail hx
  obtain ⟨v,hv,_⟩ := recover_tail hy
  have hd := (h.overlap hu hy).2.2.2.2.1
  exact ((h.shift.meet hu hv).1.advance hx').1 hd

theorem Joint.double_close {f : List ℤ} (h : Joint (b::c::p) (a::d::e::f::q) w) :
    Close (sites (d.reverse::a.reverse::b::c::p)) ∨ Close (sites (a::d::e::f::q)) := by
  by_contra! hh
  obtain ⟨_,hx⟩ := recover_of_separated h.shift.shift.left hh.1
  obtain ⟨_,hy⟩ := recover_of_separated h.right hh.2
  exact h.no_double hx hy

end Burau4.TurnCollection.Interior
