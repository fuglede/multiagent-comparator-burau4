import Proofs.CompassFlankFrame

/-! Read the action of an arbitrary middle word on the last coordinate. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def rot (d : Bool) : M := if d then refl else 1
def face (d : Bool) : ℤ := if d then 2 else -1
def signed (d : Bool) (k : ℤ) := if d then -k else k
def last (A : M) : Coord := (A 1 2,A 2 2)

theorem frame (d : Bool) (k : ℤ) :
    X (generator (face d) k) = rot d * W (signed d k) * rot d := by
  cases d
  · simp [face,rot,signed,W]
  · exact right_frame k

theorem col_rot (d : Bool) (A : M) : col (A * rot d) = col A := by
  cases d
  · simp [rot]
  · simp [rot,col,Matrix.mul_apply,Fin.sum_univ_three,refl]

theorem reach_rot (d : Bool) (A : M) : Reach (col (rot d * A)) ↔ Reach (col A) := by
  cases d
  · simp [rot]
  · exact (col_refl A).symm ▸ reach_mirror (col A)

theorem last_refl (A : M) : last (refl*A) = mirror (last A) := by
  simp [last,mirror,refl,Matrix.mul_apply,Fin.sum_univ_three]

theorem last_axis (i : ℤ) (A : M) : last (diagonalStep i * A) = turn i (last A) := by
  simp [last,turn,diagonalStep]

theorem track_vertex {u : F2} (h : u ∈ H) {A : M} (e : Track (last A)) :
    Track (last (X u*A)) := by
  obtain ⟨l,rfl⟩ := represent h
  clear h
  induction l with
  | nil => rwa [prod_nil,X_one,one_mul]
  | cons p l ih =>
    obtain ⟨d,k⟩ := p
    rw [prod_cons,X_mul,mul_assoc]
    cases d
    · rw [show color false = axisGen from rfl,axis_matrix,last_axis]; exact ih.move _
    · rw [color_matrix,mul_assoc,mul_assoc,last_refl,last_axis,last_refl]
      exact (ih.flip.move _).flip

theorem track_rot {A : M} (h : Track (last A)) (d : Bool) :
    Track (last (rot d * A)) := by
  cases d
  · rwa [rot,ite_eq_right (by decide),one_mul]
  · change Track (last (refl*A))
    rw [last_refl]; exact h.flip

def middle (d e : Bool) (u : F2) := rot d * (X u * rot e)

theorem track_middle {u : F2} (hu : u ∈ H) (d e : Bool) :
    Track (last (middle d e u)) := by
  apply track_rot
  apply track_vertex hu
  rw [← mul_one (rot e)]
  exact track_rot (by simpa [last,seed] using Track.start) _

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
