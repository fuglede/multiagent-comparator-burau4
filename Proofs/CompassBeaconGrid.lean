import Proofs.CompassBeaconIntersect

/-! The positive quadrant has one peripheral generator for each unit square. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

open Middle

abbrev Tiles := FreeGroup (ℕ × ℕ)

def anchor (i j : ℤ) := axisGen^i*crossGen^j
def corner (d : ℕ × ℕ) := anchor d.1 ((d.2:ℤ)+1)
def grid : Tiles →* F2 := FreeGroup.lift fun d => square (corner d)

theorem grid_of (d : ℕ × ℕ) : grid (FreeGroup.of d)=square (corner d) :=
  FreeGroup.lift_apply_of

theorem anchor_address (i j : ℤ) : address (anchor i j)=(i,j) := by
  rw [address,anchor,map_mul,map_zpow,map_zpow,exchange_a,exchange_b]
  simp [Middle.indexB,countB,axisGen,crossGen]

theorem corner_address (d : ℕ × ℕ) : address (corner d)=((d.1:ℤ),(d.2:ℤ)+1) := anchor_address _ _

theorem grid_address (w : Tiles) : address (grid w)=0 := by
  induction w using FreeGroup.induction_on with
  | one => simp [address,Middle.indexB]
  | of d => rw [grid_of,address_square]
  | inv_of d h =>
    have t := address_mul (grid (FreeGroup.of d)) ((grid (FreeGroup.of d))⁻¹)
    rw [mul_inv_cancel,h,zero_add] at t
    rw [map_inv,← t]
    simp [address,Middle.indexB]
  | mul x y a b => rw [map_mul,address_mul,a,b,add_zero]

def border (i : ℕ) : ℕ → Tiles
  | 0 => 1
  | j+1 => FreeGroup.of (i,j)*border i j

theorem cross_edge (i j : ℕ) :
    anchor i j*axisGen=grid (border i j)*anchor ((i:ℤ)+1) j := by
  induction j with
  | zero => simp [anchor,border,zpow_add_one]
  | succ j ih =>
    rw [border,map_mul,grid_of,corner,show anchor i ((j:ℤ)+1)=anchor i j*crossGen by
      rw [anchor,anchor,zpow_add_one,mul_assoc]]
    rw [Nat.cast_succ,show ∀ l : ℤ, anchor l ((j:ℤ)+1)=anchor l j*crossGen by
      intro l; rw [anchor,anchor,zpow_add_one,mul_assoc],show
      anchor ((i:ℤ)+1) ((j:ℤ)+1)=anchor ((i:ℤ)+1) j*crossGen by
      rw [anchor,anchor,zpow_add_one crossGen, mul_assoc (axisGen ^ ((i:ℤ)+1))],mul_assoc _ (grid _),← mul_assoc (grid _),← ih,square,loop_word]
    group

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
