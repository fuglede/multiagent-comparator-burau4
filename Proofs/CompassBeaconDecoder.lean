import Proofs.CompassBeaconGrid

/-! A permutation action distinguishes the entire quadrant from the exterior square. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

abbrev Register := Tiles × Tiles
abbrev State := ℤ × ℤ × Register

def record (d : Tiles) : Equiv.Perm Register where
  toFun x := (d*x.1,x.2)
  invFun x := (d⁻¹*x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

def label (i j : ℤ) : Equiv.Perm Register :=
  if j<0 then Equiv.prodComm _ _ else record (border i.toNat j.toNat)

def west : Equiv.Perm State where
  toFun s := (s.1-1,s.2.1,label (s.1-1) s.2.1 s.2.2)
  invFun s := (s.1+1,s.2.1,(label s.1 s.2.1)⁻¹ s.2.2)
  left_inv s := by simp
  right_inv s := by simp

def south : Equiv.Perm State where
  toFun s := (s.1,s.2.1-1,s.2.2)
  invFun s := (s.1,s.2.1+1,s.2.2)
  left_inv s := by simp
  right_inv s := by simp

def decode : F2 →* Equiv.Perm State :=
  FreeGroup.lift fun d => if d then south else west

theorem decode_a : decode axisGen=west := FreeGroup.lift_apply_of
theorem decode_b : decode crossGen=south := FreeGroup.lift_apply_of

theorem decode_loop (i j : ℤ) (r : Register) :
    decode loop (i,j,r)=(i,j,label i j ((label i (j-1))⁻¹ r)) := by
  rw [loop_word]
  simp only [map_mul,map_inv,decode_a,decode_b,Equiv.Perm.mul_apply]
  change (i+1-1,j-1+1,label (i+1-1) (j-1+1) ((label i (j-1))⁻¹ r))=_
  rw [add_sub_cancel_right,sub_add_cancel]

theorem decode_exterior (x y : Tiles) :
    decode loop (0,0,x,y)=(0,0,y,x) := by
  rw [decode_loop]
  simp [label,border,record]

theorem decode_cell (i j : ℕ) (x y : Tiles) :
    decode loop (i,(j:ℤ)+1,x,y)=((i:ℤ),(j:ℤ)+1,FreeGroup.of (i,j)*x,y) := by
  rw [decode_loop]
  simp [label,show ¬(j:ℤ)+1<0 by omega,show ¬(j:ℤ)<0 by omega,border,record,mul_assoc]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
