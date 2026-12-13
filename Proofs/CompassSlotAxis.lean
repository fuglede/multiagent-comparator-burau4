import Proofs.CompassSlotLinear

/-! The second slot has a distinguished line. Its coefficient in
every suffix is nonzero, so a flat pair transports that line. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def axis (d : Bool) : PM := if d then projector else qLine

def vec (d : Bool) : PM := if d then !![1,0,0;-X,0,0;X,0,0] else !![X,0,0;1,0,0;-1,0,0]

def read (d : Bool) (A : PM) : ℤ[X] :=
  (if d then A 0 0 else X*A 0 0) + A 1 0 + X*A 2 0

theorem axis_pick (d : Bool) (A : PM) :
    axis d * (A * pick) = read d A • vec d := by
  apply Matrix.ext
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;>
    simp [read,axis,vec,projector,qLine,jump,pick,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem read_ne (d : Bool) (r : List Bool) : read d (pencil r) ≠ 0 := by
  cases d
  · have hh := response_unit [] r
    have he : response [] r = -(X * read false (pencil r)) := by
      simp [response,show pencil [] = 1 from rfl,read,jump,Matrix.mul_apply,Fin.sum_univ_three]
      ring
    intro hz
    simp [he,hz] at hh
  · have he : bridge false true r = read true (pencil r) := by
      simp [bridge,edge,read,projector,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct]
    rw [← he]
    exact bridge_left_ne _ _

def Carries (m : List Bool) (d : Bool) : Prop :=
  planePart * (pencil m * vec d) = 0

theorem Flat.carries {m r : List Bool} {d : Bool} (h : Flat m r d) : Carries m d := by
  have he : planePart * pencil m * axis d * firstCol r = 0 := by
    cases d <;> exact h false
  rw [firstCol,mul_assoc,axis_pick,mul_smul_comm,mul_assoc] at he
  exact (smul_eq_zero.mp he).resolve_left (read_ne _ _)

theorem vec_ne (d : Bool) : vec d ≠ 0 := by
  intro h
  have he := congrArg (fun Z : PM => Z 1 0) h
  cases d <;> simp [vec] at he

theorem Carries.image {m : List Bool} {d : Bool} (h : Carries m d) :
    disc • (pencil m * vec d) = read true (pencil m * vec d) • vec true := by
  rw [Carries,planePart,sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at h
  have hp : pencil m * vec d * pick = pencil m * vec d := by
    rw [mul_assoc]
    cases d <;> simp [vec,pick]
  rw [h,← axis_pick,hp]
  rfl

end
end Burau4.Compass.OpenSlot
