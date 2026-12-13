import Proofs.CompassSignSeven

/-! In the triangular lattice the change in pair count from swapping
adjacent blocks is exactly the determinant of their displacement vectors. -/
namespace Burau4.Compass.Hex
open scoped Fin.CommRing
noncomputable section

def dx (w : Path) := h w 0 - h w 3 - h w 2 + h w 5
def dy (w : Path) := h w 1 - h w 4 + h w 2 - h w 5

def wedge (u v : Path) := dx u * dy v - dy u * dx v

theorem wedge_cons (i : Fin 6) (u v : Path) :
    wedge (i::u) v = wedge u v + ahead i v - ahead (i+3) v := by
  fin_cases i <;> norm_num [wedge,dx,dy,h_cons,ahead] <;> ring

theorem bad_wedge (u v : Path) : bad (u++v) - bad (v++u) = wedge u v := by
  induction u with
  | nil => simp [wedge,dx,dy,h]
  | cons i u ih =>
    rw [List.cons_append,bad,bad_insert,wedge_cons,← ih]
    simp only [ahead,h_append]
    ring

theorem swap_counts (l u v r : Path) (i : Fin 6) :
    h (l++(u++v)++r) i = h (l++(v++u)++r) i := by
  simp only [h_append]
  ring

theorem bad_swap (l u v r : Path) :
    bad (l++(u++v)++r) - bad (l++(v++u)++r) = wedge u v := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction r using List.reverseRecOn with
    | nil => simpa using bad_wedge u v
    | append_singleton r i ih =>
      rw [← List.append_assoc,← List.append_assoc,bad_insert,bad_insert]
      simp only [List.append_nil,ahead,h_append] at *
      linear_combination ih
  | cons i l ih =>
    simp only [List.cons_append,bad,ahead,swap_counts l u v r]
    linear_combination ih

theorem wedge_bound {w : Path} (hb : Balanced w) {l u v r : Path}
    (hw : w = l++(u++v)++r) : score w + 4*wedge u v ≤ 4*bad w := by
  subst w
  have hh : Balanced (l++(v++u)++r) := by
    simpa only [Balanced,swap_counts l u v r] using hb
  have hc := score_bound _ hh
  have he : score (l++(u++v)++r) = score (l++(v++u)++r) := by
    simp only [score,swap_counts l u v r]
  rw [he,← bad_swap l u v r]
  linarith only [hc]

end
end Burau4.Compass.Hex
