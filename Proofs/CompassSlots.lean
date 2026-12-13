import Proofs.CompassCrossRecover

/-! A shorter counterexample or a lexicographic improvement would
preserve the square equation. Thus all three two-slot restrictions
can be imposed at once in the faithfulness criterion. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def reduced (m : ℕ) : Set (List Bool) :=
  {l | l ∈ survivors m ∧ CrossTests l}

theorem reduced_finite (m : ℕ) : (reduced m).Finite :=
  (survivors_finite m).subset (fun _ hl => hl.1)

theorem shortest_of_failure (h : ¬ Faithful) :
    ∃ w : List Bool, Square w ∧ w.length % 2 = 1 ∧ Shortest w := by
  rw [faithful_iff_binary] at h
  push Not at h
  obtain ⟨l,hc,hn,ho,he⟩ := h
  let p := fun n => ∃ w : List Bool, Square w ∧ w.length % 2 = 1 ∧ w.length = n
  have hp : ∃ n, p n := ⟨_,l,⟨hc,by omega,he⟩,ho,rfl⟩
  classical
  obtain ⟨w,hw,hodd,hl⟩ := Nat.find_spec hp
  refine ⟨w,hw,hodd,?_⟩
  intro u hu ho
  rw [hl]
  exact Nat.find_min' hp ⟨u,hu,ho,rfl⟩

theorem orient_shortest (h : ¬ Faithful) :
    ∃ w : List Bool, Square w ∧ w.length % 2 = 1 ∧ Shortest w ∧
      w.count false < w.count true := by
  obtain ⟨w,hw,ho,hm⟩ := shortest_of_failure h
  rcases lt_or_ge (w.count false) (w.count true) with he|he
  · exact ⟨w,hw,ho,hm,he⟩
  · have hh : (flip w).length = w.length := List.length_map _
    refine ⟨flip w,hw.flip_dir,hh ▸ ho,fun u hu ho => by rw [hh]; exact hm u hu ho,?_⟩
    rw [(flip_counts _).1,(flip_counts _).2]
    have := counts w
    omega

theorem minimal_witness (h : ¬ Faithful) :
    ∃ m, ∃ l ∈ reduced m, Square l ∧ Shortest l := by
  obtain ⟨w,hw,ho,hm,hq⟩ := orient_shortest h
  obtain ⟨l,hl,hf,hs,hk⟩ := hw.best ho
  have hn : l.length % 2 = 1 := hl ▸ ho
  have ht := odd_length hs hn
  have hc : l.count false < l.count true := by
    have := counts w
    have := counts l
    omega
  have he := hs.seven ht hn hc
  have hmin : Shortest l := fun u hu hi => by rw [← hl]; exact hm u hu hi
  exact ⟨_,l,⟨⟨hs.mem_stratum ht hn hc,he.1,he.2,hk⟩,hmin.cross hs hn⟩,hs,hmin⟩

theorem faithful_iff_slots :
    Faithful ↔ ∀ m, ∀ l ∈ reduced m, (pencil l).trace ≠ X^high l := by
  refine ⟨fun h m l hl => faithful_iff_canonical.mp h m l hl.1,fun ht => ?_⟩
  by_contra hf
  obtain ⟨m,l,hl,hs,_⟩ := minimal_witness hf
  have hc : Candidate l := hl.1.1.2.2.2.1
  exact ht m l hl ((trace_iff hs.closed hc.2.2.1).mpr hs.eq)

end
end Burau4.Compass
