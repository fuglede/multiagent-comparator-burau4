import Proofs.CompassHeightsProfile

/-! Minimize span over the entire class of equal-count scalar identities. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

def Least (n : ℕ) : Prop :=
  ∀ m : ℕ, ∀ k w, IdentityCycle w → Band m k w → n ≤ m

variable {n : ℕ} {k : ℤ} {w : List Bool}

theorem finite_band (w : List Bool) : Band (↑(2*w.length : ℕ)) w.length w := by
  intro l r e
  have hp := List.count_le_length (a := true) (l := l)
  have hq := List.count_le_length (a := false) (l := l)
  have hh : w.length = l.length + r.length := by rw [e,List.length_append]
  unfold rise
  omega

theorem has_least (hf : ¬ Faithful) :
    ∃ (n : ℕ), ∃ k w, Least n ∧ IdentityCycle w ∧ Band n k w := by
  classical
  have ex : ∃ n : ℕ, ∃ k w, IdentityCycle w ∧ Band n k w := by
    obtain ⟨w,hw⟩ := identity_of_failure hf
    exact ⟨_,_,_,hw,finite_band w⟩
  obtain ⟨k,w,hw,hb⟩ := Nat.find_spec ex
  exact ⟨_,k,w,fun _ k w h b => Nat.find_min' ex ⟨k,w,h,b⟩,hw,hb⟩

theorem Least.bottom (hm : Least n) (hw : IdentityCycle w) (hb : Band n k w) :
    ∃ l r, w = l ++ r ∧ k + rise l = 0 := by
  by_contra! h
  have h1 : 0 < n := by
    have := h [] w rfl
    simp at this
    have := hb.start
    omega
  have hh : Band (↑(n-1 : ℕ)) (k-1) w := by
    intro l r he
    have := hb l r he
    have := h l r he
    omega
  have := hm _ _ _ hw hh
  omega

theorem Least.ground (hm : Least n) (hw : IdentityCycle w) (hb : Band n k w) :
    ∃ u, IdentityCycle u ∧ Band n 0 u := by
  obtain ⟨l,r,rfl,hl⟩ := hm.bottom hw hb
  exact ⟨r++l,hw.turn List.isRotated_append,hl ▸ hb.rotate (level hw)⟩

theorem Least.top (hm : Least n) (hw : IdentityCycle w) (hb : Band n k w) :
    ∃ l r, w = l ++ r ∧ k + rise l = n := by
  by_contra! h
  have h1 : 0 < n := by
    have := h [] w rfl
    simp at this
    have := hb.start
    omega
  have hh : Band (↑(n-1 : ℕ)) k w := by
    intro l r he
    have := hb l r he
    have := h l r he
    omega
  have := hm _ _ _ hw hh
  omega


theorem first_up (hw : IdentityCycle w) (hb : Band n 0 w) :
    ∃ r, w = true::r := by
  cases w with
  | nil => have := hw.positive; simp at this
  | cons d w =>
    cases d
    · have := ((band_cons false).mp hb).2.start
      simp at this
    · exact ⟨_,rfl⟩

end
end Burau4.Compass.Heights
