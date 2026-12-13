import Proofs.CompassPivotBounds

/-! Order returns first by Q count, then by length. Ties inherit every minimality test. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open OpenSlot (MinimalLine Carries)

structure First (w : List Bool) : Prop extends MinimalLine w where
  first : ∀ v : List Bool, false ∈ v → Carries v true →
    w.count false ≤ v.count false ∧ (v.count false = w.count false → w.length ≤ v.length)

theorem first_of_not_faithful (hf : ¬ Faithful) : ∃ w, First w := by
  obtain ⟨u,hu⟩ := OpenSlot.minimalLine_of_not_faithful hf
  classical
  have he : ∃ q, ∃ t : List Bool, false ∈ t ∧ Carries t true ∧ t.count false = q :=
    ⟨_,u,hu.hasQ,hu.returns,rfl⟩
  obtain ⟨v,hv,hr,hn⟩ := Nat.find_spec he
  have hl : ∃ n, ∃ t : List Bool, false ∈ t ∧ Carries t true ∧
      t.count false = Nat.find he ∧ t.length = n := ⟨_,v,hv,hr,hn,rfl⟩
  obtain ⟨w,hw,ht,hq,hk⟩ := Nat.find_spec hl
  have hmin (t : List Bool) (ha : false ∈ t) (hb : Carries t true) :
      w.count false ≤ t.count false ∧ (t.count false = w.count false → w.length ≤ t.length) := by
    rw [hq,hk]
    exact ⟨Nat.find_min' he ⟨t,ha,hb,rfl⟩,fun hc => Nat.find_min' hl ⟨t,ha,hb,hc,rfl⟩⟩
  refine ⟨w,⟨hw,ht,?_⟩,hmin⟩
  intro t ha hb hc _
  exact (hmin t ha hb).2 (le_antisymm hc (hmin t ha hb).1)

variable {w v : List Bool}

theorem First.order (h : First w) (s : Share w v) :
    w.count false ≤ v.count false ∧ (v.count false = w.count false → w.length ≤ v.length) :=
  h.first _ (s.letter.mpr h.hasQ) (s.returns.mp h.returns)

theorem First.tie (h : First w) (s : Share w v)
    (hq : v.count false = w.count false) (hl : v.length = w.length) : First v := by
  have ht := s.returns.mp h.returns
  refine ⟨⟨s.letter.mpr h.hasQ,ht,?_⟩,?_⟩
  · intro t ha hb hc _
    rw [hq] at hc
    exact hl.le.trans ((h.first t ha hb).2 (le_antisymm hc (h.first t ha hb).1))
  · rw [hq,hl]
    exact h.first


theorem First.loss_le (h : First w) (a : Bool) :
    loss a false (legs a w) ≤ gain a false (legs a w) := by
  have := (h.order (share_move a w)).1
  have := move_delta a w
  omega

theorem First.third (h : First w) :
    loss false false (legs false (true::w)) ≤ gain false false (legs false (true::w)) := by
  have := (h.order ((prepend w).trans (share_move false _))).1
  have he := move_delta false (true::w)
  simp only [List.count_cons_of_ne (by decide : true ≠ false)] at he
  omega

def budget (w : List Bool) :=
  (∀ a, loss a false (legs a w) ≤ gain a false (legs a w)) ∧
  loss false false (legs false (true::w)) ≤ gain false false (legs false (true::w))

theorem First.budget (h : First w) : Pivot.budget w := ⟨h.loss_le,h.third⟩
end
end Burau4.Compass.Pivot
