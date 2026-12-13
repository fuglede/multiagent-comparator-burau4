import Proofs.CompassHeightsCrossings

/-! After minimizing width, minimize crossings. Every crossing must go straight through. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

structure Tight (n : ℕ) (k : ℤ) (w : List Bool) : Prop extends IdentityCycle w where
  band : Band n k w
  least : Least n
  min : ∀ i u, IdentityCycle u → Band n i u → crossings k w ≤ crossings i u

variable {n : ℕ} {k : ℤ} {w v : List Bool}

theorem has_tight (hf : ¬ Faithful) : ∃ n k w, Tight n k w := by
  classical
  obtain ⟨n,k,w,hm,hw,hb⟩ := has_least hf
  have ex : ∃ t, ∃ i u, IdentityCycle u ∧ Band n i u ∧ crossings i u = t :=
    ⟨_,k,w,hw,hb,rfl⟩
  obtain ⟨i,u,hu,hs,he⟩ := Nat.find_spec ex
  exact ⟨n,i,u,hu,hs,hm,fun j v hv ht => he ▸ Nat.find_min' ex ⟨j,v,hv,ht,rfl⟩⟩

theorem Tight.turn (h : Tight n k (w++v)) : Tight n (k+rise w) (v++w) := by
  have hz := level h.toIdentityCycle
  exact ⟨h.toIdentityCycle.turn List.isRotated_append,h.band.rotate hz,h.least,
    by rw [crossings_rotate hz]; exact h.min⟩

theorem Tight.residue (h : Tight n k w) : (n : ℤ) % 3 = 2 := by
  have := h.least.residue h.toIdentityCycle h.band
  omega

theorem Tight.flipDir (h : Tight n k w) : Tight n (n-k) (flip w) :=
  ⟨h.toIdentityCycle.flipDir,h.band.flipDir,h.least,by rw [crossings_flip h.residue]; exact h.min⟩

theorem Tight.bounce (h : Tight n k (true::false::w)) : k % 3 ≠ 2 := by
  intro hk
  let l := Pivot.legs false (true::false::w)
  have he : Pivot.read false l = true::false::w := (cycle_parse h.closed false).1
  have hb : 0 < bounces false l := by
    change 0 < bounces false (.back :: Pivot.legs false w)
    simp [bounces]
  rw [← he] at h
  have := h.min _ _ h.toIdentityCycle.pivot (stay false l hk h.band)
  have := saved false l hk
  omega

theorem Tight.straight (h : Tight n k (d::e::w)) (hc : charge k d = 1) : d = e := by
  have := h.residue
  cases d <;> cases e
  · rfl
  · have hh := Tight.bounce (n := n) (k := n-k) (w := flip w) h.flipDir
    simp [charge] at hc
    omega
  · have := h.bounce
    simp [charge] at hc
    omega
  · rfl

end
end Burau4.Compass.Heights
