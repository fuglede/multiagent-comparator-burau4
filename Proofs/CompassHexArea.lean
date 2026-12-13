import Proofs.CompassBlockArea

/-! The integer area in lattice triangle units is additive across
closed pieces. It is positive in the clockwise orientation. -/
namespace Burau4.Compass.Hex
open scoped Fin.CommRing
noncomputable section

def area (w : Path) : ℤ :=
  let x := h w 0 + h w 3
  let y := h w 1 + h w 4
  let z := h w 2 + h w 5
  x*y + y*z + z*x - 2*bad w

theorem area_cons (i : Fin 6) (w : Path) :
    area (i::w) = area w - ahead i w + ahead (i+3) w := by
  fin_cases i <;> norm_num [area,h_cons,bad,ahead] <;> ring

theorem area_append (u v : Path) :
    area (u++v) = area u + area v - wedge u v := by
  induction u with
  | nil => simp [wedge,dx,dy,area,bad,h]
  | cons i u ih =>
    rw [List.cons_append,area_cons,area_cons,ih,wedge_cons]
    simp only [ahead,h_append]
    ring

theorem balanced_iff (w : Path) : Balanced w ↔ dx w = 0 ∧ dy w = 0 := by
  unfold Balanced dx dy
  omega

theorem split_closed {l s r : Path} (hw : Balanced (l++s++r)) (hs : Balanced s) :
    Balanced (l++r) ∧ area (l++s++r) = area (l++r) + area s := by
  rw [balanced_iff] at hs hw ⊢
  have hx (a b) : dx (a++b) = dx a + dx b := by simp only [dx,h_append]; ring
  have hy (a b) : dy (a++b) = dy a + dy b := by simp only [dy,h_append]; ring
  simp only [area_append,wedge,hx,hy,hs,add_zero] at hw ⊢
  exact ⟨hw,by ring⟩

theorem length_sum (w : Path) : (w.length : ℤ) =
    h w 0 + h w 3 + (h w 1 + h w 4) + (h w 2 + h w 5) := by
  induction w with
  | nil => simp [h]
  | cons i w ih => fin_cases i <;> norm_num [h_cons] <;> omega

theorem area_bound {w : Path} (hw : Balanced w) :
    6 * area w ≤ (w.length : ℤ)^2 := by
  have hs := score_bound _ hw
  rw [length_sum]
  let x := h w 0 + h w 3
  let y := h w 1 + h w 4
  let z := h w 2 + h w 5
  let t := h w 0 - h w 3
  change x*y+y*z+z*x+t^2 ≤ 4*bad w at hs
  change 6*(x*y+y*z+z*x-2*bad w) ≤ (x+y+z)^2
  linarith only [hs,sq_nonneg t,sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

end
end Burau4.Compass.Hex
