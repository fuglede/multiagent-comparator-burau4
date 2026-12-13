import Proofs.CompassIncidenceTie

/-! The reachable pair width inequality, expressed using the dual column. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col

def Gap (v : Col) (j : ℤ) := ∃ i, Peak v.c i ∧ Cap v.y (i+j)

theorem Gap.offset_le {v : Col} {j : ℤ} (g : Gap v j) (hn : v.y ≠ 0) :
    offset v.pair ≤ j := by
  obtain ⟨i,a,b⟩ := g
  obtain ⟨h,_,e,_⟩ := finite_ends hn
  have t : Peak v.y h := e.hi
  have := t.le b
  simp only [offset,pair,t.high_eq,a.high_eq]
  omega

theorem dual_offset (v : Col) (hn : v.c ≠ 0) :
    width v.y - width v.c = offset v.pair + offset v.dual.pair + 1 := by
  obtain ⟨_,i,e,_⟩ := finite_ends hn
  have t : Peak (invert v.c) i := e.lo
  simp only [width,offset,pair,dual,t.high_eq,(t.shift 1).high_eq]
  omega

theorem Gap.test {v : Col} {j r : ℤ} (a : Gap v j) (b : Gap v.dual r)
    (e : Reach v.pair) : 0 ≤ j+r+1 ∧ (j+r+1 = 0 → Local v.pair (offset v.pair)) := by
  have hn : v.c ≠ 0 := by obtain ⟨_,s,_⟩ := a; exact s.ne
  have hp : v.pair ≠ 0 := fun h => hn (congrArg Prod.snd h)
  obtain ⟨y,_,s⟩ := e.shape hp
  have ho := a.offset_le y
  have hy : invert v.y ≠ 0 := by
    intro h
    apply y
    change v.y = 0
    have he : invert (invert v.y) = v.y := by ext i; simp [invert_apply]
    rw [← he,h,map_zero]
  have hu := b.offset_le hy
  have hd := dual_offset v hn
  change width v.y = width v.c + 1 ∨ _ at s
  rcases s with s|s
  · exact ⟨by omega,by omega⟩
  have he : turn (offset v.pair) (align v.pair) = v.pair := turn_right _ _
  have hw : width v.y = width v.c := by
    have hu : (align v.pair).1 = -(align v.pair).2 := eq_neg_of_add_eq_zero_left s
    obtain ⟨i,l,a,_⟩ := finite_ends hn
    have t : Ends (align v.pair).1 i l := by rw [hu]; exact a.neg
    have h := (measure ((ends_T (offset v.pair)).mul t)).2.1
    rw [show T (offset v.pair)*(align v.pair).1 = v.y from congrArg Prod.fst he] at h
    rw [h,(measure a).2.1]; omega
  refine ⟨by omega,fun _ => ?_⟩
  have h := (local_line s).move (offset v.pair)
  rwa [he,zero_add] at h

theorem large {n : ℕ} {k : ℤ} (hn : 0 < n) (hk : 3 ≤ k) :
    ∃ i j, Gap (finish n k) i ∧ Gap (finish n (-k)) j ∧ i+j+1 < 0 := by
  by_cases e : n = 1
  · subst n
    obtain ⟨_,a⟩ := up_stage hn (by omega : 2 ≤ k)
    obtain ⟨_,b⟩ := down_stage hn hk
    refine ⟨-2*k-2,k-2,?_,?_,by omega⟩
    · exact ⟨_,(up a.toState (show 2 ≤ k by omega)).c,(a.y.shift (-k)).mono (by omega)⟩
    · refine ⟨_,(down b.toState (show 2 ≤ k by omega)).2,?_⟩
      change Cap (T (- -k)*_) _
      rw [neg_neg]
      exact (b.y.shift k).mono (by omega)
  exact ⟨-1,-1,up_finish hn (by omega : 2 ≤ k),down_finish (by omega : 2 ≤ n) hk,by decide⟩

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
