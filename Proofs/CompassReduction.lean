import Proofs.CompassFlip
import Proofs.CompassDefect
import Proofs.TurnCounts

/-! Reduce faithfulness to binary words meeting combinatorial
conditions on whole cycles and cyclic subintervals, in both directions. -/
namespace Burau4.Compass
open ReflectionWords
noncomputable section

def Tests (l : List Bool) : Prop :=
  Defect l ∧
  (∀ b, encodeTiles b = l → result b ^ 2 = 0) ∧
  (∀ b r, encodeTiles b ++ r = l ++ l →
    r ≠ [] → r.length + drops b + 2 ≤ high l * 2 → result b = 0) ∧
  (∀ s r, s ++ r = l ++ l → r.length ≤ high l * 2 →
    const (pencil s) * const seam = 0)

theorem Square.tests {l : List Bool} (h : Square l) : Tests l := by
  have he : pencil (l++l) = scalar (high l * 2) := by rw [pencil_append,← pow_two,h.eq]
  have hh : 0 < high l := drops_lt h.closed h.nonempty (by simp)
  refine ⟨h.defect,?_,?_,?_⟩
  · rintro b rfl
    exact tiles_zero b h.closed h.nonempty h.eq
  · intro b r hr hn hlen
    exact (realizes_tiles b).interval (by rw [hr,he])
      hn hlen
  · intro s r hr hlen
    exact interval_zero (by rw [hr,he]) (by omega : 0 < high l * 2) hlen

def Candidate (l : List Bool) : Prop :=
  Closed l ∧ 3 ≤ l.length ∧ l.length % 2 = 1 ∧
  (∀ c : Color, 8 ≤ (route none l).count c) ∧
  ∀ r, l ~r r → Tests r ∧ Tests (flip r) ∧ Tests r.reverse ∧ Tests (back r)

theorem candidate {l : List Bool} (h : Square l) (hn : 3 ≤ l.length)
    (ho : l.length % 2 = 1) : Candidate l := by
  refine ⟨h.closed,hn,ho,?_,?_⟩
  · have he := (power_iff none h.closed 2).mpr h.eq
    obtain ⟨hr,_,hcy⟩ := List.isChain_append.mp (route_chain none l)
    have hh : (route none l).head? = [finish none l].head? := by
      rw [(closed_iff _ _).mp h.closed]
      cases l <;> first | rfl | simp at hn
    exact TurnCollection.odd_square_count _ hr (by rw [hh]; exact hcy) (by rwa [route_length]) he
  · intro r hr
    have hh := h.rotate hr
    exact ⟨hh.tests,hh.flip_dir.tests,hh.rev.tests,hh.backwards.tests⟩

theorem faithful_iff_candidates :
    Faithful ↔ ∀ l, Candidate l → pencil l ^ 2 ≠ scalar (high l * 2) := by
  rw [faithful_iff_binary]
  exact ⟨fun h l hl => h l hl.1 hl.2.1 hl.2.2.1,
    fun h l hc hn ho he => h l (candidate ⟨hc,by omega,he⟩ hn ho) he⟩

end
end Burau4.Compass
