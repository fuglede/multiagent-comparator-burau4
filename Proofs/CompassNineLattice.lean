import Proofs.CompassNineTransport

/-! The nine projective states are the lattice vertices modulo three. -/
namespace Burau4.Compass.Nine
noncomputable section

def cx : I → ℤ := ![0,1,0,2,2,2,1,0,1]
def cy : I → ℤ := ![0,0,1,2,1,0,1,2,2]

theorem moves (i : I) :
    cx (move true i) = (-cy i)%3 ∧ cy (move true i) = (cx i + cy i)%3 ∧
    cx (move false i) = (1 + cx i + cy i)%3 ∧ cy (move false i) = (-cx i)%3 := by
  fin_cases i <;> decide

theorem coord_path (w : List Bool) :
    2*Hex.dx (Hex.path w) = 1 - coord w 2 ∧
    2*Hex.dy (Hex.path w) = -1 - coord w 1 := by
  have he := hist_coord w
  dsimp only at he
  simp only [Hex.dx,Hex.dy,Hex.h_hist]
  omega

theorem position (w : List Bool) :
    cx (state w) = Hex.dx (Hex.path w) % 3 ∧
    cy (state w) = Hex.dy (Hex.path w) % 3 := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons d w ih =>
    have hh := coord_path (d::w)
    have h := coord_path w
    have hu := coord_sum w
    have ht := moves (state w)
    rw [state]
    cases d
    · obtain ⟨_,hb,hc⟩ := Prod.mk.inj (coord_q w) |>.imp_right Prod.mk.inj
      omega
    · obtain ⟨_,hb,hc⟩ := Prod.mk.inj (coord_p w) |>.imp_right Prod.mk.inj
      omega

def origin (s : Hex.Path) : Prop := 3 ∣ Hex.dx s ∧ 3 ∣ Hex.dy s

theorem state_zero (w : List Bool) : state w = 0 ↔ origin (Hex.path w) := by
  have he (i : I) : i = 0 ↔ cx i = 0 ∧ cy i = 0 := by fin_cases i <;> decide
  rw [he,(position w).1,(position w).2]
  unfold origin
  omega

theorem at_origin {w : List Bool} (hr : OpenSlot.Carries w true) : state w = 0 := by
  rw [state_zero,origin]
  obtain ⟨hx,hy⟩ := (Hex.balanced_iff _).mp hr.balanced
  simp [hx,hy]

end
end Burau4.Compass.Nine
