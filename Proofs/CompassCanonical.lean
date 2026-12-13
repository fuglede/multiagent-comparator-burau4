import Proofs.CompassSplitBack

/-! A simultaneous choice for every two slots in both directions.
For a fixed length and letter count, select a lexicographic maximum
among the actual solutions before imposing the local tests. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def Canonical (l : List Bool) : Prop :=
  AllSplits l ∧ AllSplits (back l) ∧ ∀ r, l ~r r → r ≤ l ∧ r.reverse ≤ l

theorem Square.best {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) :
    ∃ z, w.length = z.length ∧ w.count false = z.count false ∧ Square z ∧ Canonical z := by
  let s := {z : List Bool | w.length = z.length ∧ w.count false = z.count false ∧ Square z}
  have hs : s.Finite := finite_by_length w.length (fun _ hz => hz.1.ge)
  obtain ⟨z,hz,hmax⟩ := hs.exists_maximal ⟨w,rfl,rfl,h⟩
  have he : z.length % 2 = 1 := hz.1 ▸ ho
  have nh : ¬∃ y, z < y ∧ z.length = y.length ∧ z.count false = y.count false ∧ Square y := by
    rintro ⟨y,hlt,hy,hc,hh⟩
    exact hlt.not_ge (hmax (y := y) ⟨hz.1.trans hy,hz.2.1.trans hc,hh⟩ hlt.le)
  refine ⟨z,hz.1,hz.2.1,hz.2.2,by_contra fun hp => nh (hz.2.2.larger he hp),
    by_contra fun hp => nh (hz.2.2.larger_back he hp),?_⟩
  intro r hr
  have hy := hr.perm.length_eq
  have hc := hr.perm.count_eq false
  have hh := hz.2.2.rotate hr
  exact ⟨le_of_not_gt (fun hl => nh ⟨_,hl,hy,hc,hh⟩),
    le_of_not_gt (fun hl => nh ⟨_,hl,by rw [List.length_reverse,hy],
      by rw [List.count_reverse,hc],hh.rev⟩)⟩

def survivors (m : ℕ) : Set (List Bool) :=
  {l | l ∈ stratum m ∧ 7 ≤ m ∧ l.length + m + 6 ≤ m^2 ∧ Canonical l}

theorem survivors_finite (m : ℕ) : (survivors m).Finite :=
  (stratum_finite m).subset (fun _ h => h.1)

theorem faithful_iff_canonical :
    Faithful ↔ ∀ m, ∀ l ∈ survivors m, (pencil l).trace ≠ X^high l := by
  rw [faithful_iff_seven]
  refine ⟨fun h m l hl => h m hl.2.1 l hl.1 hl.2.2.1,?_⟩
  intro ht m hm l hl hb he
  have hc := hl.2.2.2.1
  have hs : Square l := ⟨hc.1,by have := hc.2.1; omega,(trace_iff hc.1 hc.2.2.1).mp he⟩
  obtain ⟨z,hz,hq,hw,hk⟩ := hs.best hc.2.2.1
  have ho : z.length % 2 = 1 := hz ▸ hc.2.2.1
  have hp : z.count false < z.count true := by
    have := counts l
    have := counts z
    have := hl.2.1
    have := hl.1
    omega
  have hi := hw.mem_stratum (by have := hc.2.1; omega) ho hp
  rw [← hq,hl.1] at hi
  exact ht m z ⟨hi,hm,by omega,hk⟩ ((trace_iff hw.closed ho).mpr hw.eq)

end
end Burau4.Compass
