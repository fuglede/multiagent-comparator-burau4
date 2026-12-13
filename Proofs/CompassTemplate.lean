import Proofs.CompassResidues

/-! For every fixed template the existence of either kind of
solution reduces to bounded runs. The order, directions, positive
lengths and residues modulo six are preserved. -/
namespace Burau4.Compass
noncomputable section

def Fits (l r : Runs) := List.Forall₂ (fun p q =>
  p.1 = q.1 ∧ p.2%6 = q.2%6 ∧ p.2 ≤ q.2 ∧ (0 < q.2 → 0 < p.2)) l r

theorem Fits.refl (l : Runs) : Fits l l := List.forall₂_same.mpr (by simp)

theorem Fits.trans {l r s : Runs} (h : Fits l r) (g : Fits r s) : Fits l s := by
  obtain ⟨hl,hh⟩ := List.forall₂_iff_get.mp h
  obtain ⟨hr,hg⟩ := List.forall₂_iff_get.mp g
  refine List.forall₂_iff_get.mpr ⟨hl.trans hr,fun i hi hj => ?_⟩
  have hm : i < r.length := hl ▸ hi
  obtain ⟨a,b,c,d⟩ := hh i hi hm
  obtain ⟨e,f,g,h⟩ := hg i hm hj
  exact ⟨a.trans e,b.trans f,c.trans g,d ∘ h⟩

theorem Shift.fits {N B i j : ℕ} (h : Shift N B i j) (l : Runs) : Fits (down N i j l) l := by
  refine List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr ?_)
  intro p hp
  have he := h.contract_le (p.2/6)
  dsimp only [shrink]
  refine ⟨rfl,by omega,by omega,?_⟩
  have hh : j*(p.2/6)/N ≤ p.2/6 := by
    have := Nat.mul_div_le (j*(p.2/6)) N
    exact Nat.le_of_mul_le_mul_left (this.trans (Nat.mul_le_mul_right _
      (h.le.trans h.small.le))) (h.pos.trans h.small)
  intro hpos
  by_cases ht : 0 < p.2/6
  · have hs : j*(p.2/6)/N < p.2/6 :=
      (Nat.div_lt_iff_lt_mul (h.pos.trans h.small)).mpr (by
        rw [mul_comm _ N]
        exact Nat.mul_lt_mul_of_pos_right (h.le.trans_lt h.small) ht)
    have := Nat.zero_le (i*(p.2/6)/N)
    unfold contract
    omega
  · omega

/-- Preserve whichever tests the input satisfies, including both
simultaneously. The chosen lengths never exceed the input lengths. -/
theorem small_template (l : Runs) :
    ∃ r : Runs, Fits r l ∧ (∀ p ∈ r, p.2 < runBound l.length) ∧
      (pencil (writeRuns l) 0 0 = 0 → pencil (writeRuns r) 0 0 = 0) ∧
      (Square (writeRuns l) → (writeRuns l).length % 2 = 1 →
        Square (writeRuns r) ∧ (writeRuns r).length % 2 = 1) := by
  let ok (r : Runs) := Fits r l ∧
    (pencil (writeRuns l) 0 0 = 0 → pencil (writeRuns r) 0 0 = 0) ∧
    (Square (writeRuns l) → (writeRuns l).length % 2 = 1 →
      Square (writeRuns r) ∧ (writeRuns r).length % 2 = 1)
  have he : ∃ n, ∃ r, ok r ∧ (writeRuns r).length = n :=
    ⟨_,l,⟨Fits.refl l,id,fun hs ho => ⟨hs,ho⟩⟩,rfl⟩
  classical
  obtain ⟨r,⟨hf,hz,hs⟩,hr⟩ := Nat.find_spec he
  refine ⟨r,hf,?_,hz,hs⟩
  obtain ⟨N,B,i,j,h,hb,hd,hn⟩ := good_shift r
  have ht := h.track hb
  have hu : ok (down N i j r) := by
    refine ⟨(h.fits r).trans hf,fun e => h.le_one.corner ht hd (hz e),fun e ho => ?_⟩
    obtain ⟨hw,hi⟩ := hs e ho
    exact ⟨h.le_one.square ht hd hw hi,ht.data.2.trans hi⟩
  rw [← List.Forall₂.length_eq hf,hn]
  apply (h.length r).2
  exact le_antisymm (h.length r).1 (hr ▸ Nat.find_min' he ⟨_,hu,rfl⟩)

end
end Burau4.Compass
