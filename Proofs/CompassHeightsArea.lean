import Proofs.CompassHeightsSpine

/-! Three integer coordinates on the four pieces. The third keeps track of area. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

abbrev Point := ℤ × ℤ × ℤ

def act : Piece → Point → Point
  | .loop true, (x,y,z) => (x+1,y,z+y-1)
  | .loop false, (x,y,z) => (x,y+1,z-x-1)
  | .cross true, (x,y,z) => (-x,-y,z)
  | .cross false, (x,y,z) => (-x-2,2-y,z+2*(x+y))

def position (s : List Piece) := s.foldr act (0,0,0)

def decodePoint (q : ℕ) (p : Point) : ℤ × ℤ × ℤ × ℤ :=
  let (x,y,z) := p
  (1+2*x+2*y,-1-2*x,1-2*y,1+q+2*z)

theorem position_spec (s : List Piece) :
    scanMoment (expand s) = decodePoint ((expand s).count false) (position s) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [expand_cons,List.count_append,show position (b::s) = act b (position s) from rfl]
    cases b with
    | loop d | cross d =>
      cases d <;> simp [emit,scanMoment,ih,act,decodePoint] <;> omega

theorem origin {s : List Piece} (h : IdentityCycle (expand s)) :
    position s = (0,0,0) := by
  have ep := (OpenSlot.carries_scalar h.eq).endpoint
  have hh : link (expand s) = phase (expand s) ((expand s).count false) * disc := by
    change (projector * pencil (expand s) * projector) 0 0 = _
    rw [h.eq,scalar,mul_smul_comm,mul_one,smul_mul_assoc,proj_square,phase,h.length,pow_mul]
    simp [projector]
  have hm := OpenSlot.link_phase_index hh
  have ha := position_spec s
  rw [scanMoment_spec,ep.1,ep.2.1,ep.2.2,hm] at ha
  obtain ⟨x,y,z,hz⟩ : ∃ x y z, position s = (x,y,z) := ⟨_,_,_,rfl⟩
  rw [hz] at ha ⊢
  simp [decodePoint] at ha ⊢
  omega

end
end Burau4.Compass.Heights
