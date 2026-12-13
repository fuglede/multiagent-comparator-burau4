import Proofs.CompassNineSplit

/-! A short piece cannot reach a nonzero multiple of three on
the lattice unless it takes three steps in the same direction. -/
namespace Burau4.Compass.Nine
open Hex OpenSlot
noncomputable section

def thin (s : Path) := ∀ i, h s i ≤ 2

theorem small_closed {s : Path} (hs : thin s) (ho : origin s) (hn : s.length ≤ 3) :
    Balanced s := by
  have he := length_sum s
  rw [balanced_iff]
  have hx := hs 0
  have hy := hs 1
  have hz := hs 2
  have ha := hs 3
  have hb := hs 4
  have hc := hs 5
  have hbnd (t : ℤ) (ht : 3 ∣ t) (hh : -3 ≤ t ∧ t ≤ 3) : t = -3 ∨ t = 0 ∨ t = 3 := by omega
  have huv := hbnd _ ho.1 (by unfold dx Hex.h; unfold Hex.h at he; omega)
  have hva := hbnd _ ho.2 (by unfold dy Hex.h; unfold Hex.h at he; omega)
  unfold origin dx dy at *
  unfold Hex.h at *
  omega

private theorem widths {a b c : ℤ} (he : a+b+c = 7)
    (hd : (a-b)^2+(b-c)^2+(c-a)^2 = 8) : a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 3 := by
  have ht (x y z : ℤ) (hx : x+y+z = 7) (hs : (x-y)^2+(y-z)^2+(z-x)^2 = 8) : x ≤ 3 := by
    have hu : (x-y)^2 ≤ 8 := by linarith only [hs,sq_nonneg (y-z),sq_nonneg (z-x)]
    have hv : (x-z)^2 ≤ 8 := by linarith only [hs,sq_nonneg (y-z),sq_nonneg (x-y)]
    have hw : x-y ≤ 2 := by by_contra! h; nlinarith
    have hz : x-z ≤ 2 := by by_contra! h; nlinarith
    omega
  exact ⟨ht a b c he hd, ht b c a (by omega) (by linarith),ht c a b (by omega) (by linarith)⟩

theorem thin_seven {w : List Bool} (hr : MinimalLine w) (hq : w.count false = 7) :
    thin (path w) := by
  obtain ⟨a,hp⟩ := (carries_iff_phase _).mp hr.returns
  obtain ⟨_,hs,ht,_⟩ := hr.at_seven hq hp
  have hb := hr.returns.balanced
  have he := (misses_spec w).1
  unfold spread at hs
  rw [hist_misses] at hs he
  rw [hq] at he
  dsimp only at hs he
  have h := widths he hs
  have hu := sq_eq_one_iff.mp ht
  unfold imbalance at hu
  simp only [Balanced,h_hist] at hb
  intro i
  rw [h_hist]
  fin_cases i <;> norm_num <;> omega

end
end Burau4.Compass.Nine
