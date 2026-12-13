import Proofs.CompassFlankAction

/-! Strip both endpoint reflections and the monomial shift from the acceptance test. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

structure Axial (A : M) (m : ℤ) : Prop where
  line : A 0 0 = T m
  side : A 1 0 = 0 ∧ A 2 0 = 0
  top : A 0 1 = 0 ∧ A 0 2 = 0

theorem Axial.mul {A B : M} {m n : ℤ} (h : Axial A m) (t : Axial B n) :
    Axial (A*B) (m+n) := by
  constructor <;> simp only [Matrix.mul_apply,Fin.sum_univ_three,h.line,t.line,h.side.1,h.side.2,
    t.side.1,t.side.2,h.top.1,h.top.2,t.top.1,t.top.2,zero_mul,mul_zero,add_zero,T_add,and_self]

theorem axial_rot (d : Bool) : Axial (rot d) 0 := by
  cases d <;> constructor <;> simp [rot,refl]

theorem axial_middle {u : F2} {m : ℤ} (h : u ∈ H) (t : Index u m) (d e : Bool) :
    Axial (middle d e u) (-m) := by
  have v := vertex_of_mem h
  have a : Axial (X u) (-m) := ⟨t,v.side,v.top⟩
  simpa only [middle,zero_add,add_zero] using (axial_rot d).mul (a.mul (axial_rot e))

theorem through_eq {A : M} {m : ℤ} (h : Axial A m) (k l : ℤ) :
    col (W k * (A * W l)) = turn (-k) (through (last A) m k l) := by
  obtain ⟨_,z,a,b,c,d,e⟩ := W_entries k
  obtain ⟨f,g,j,_⟩ := W_entries l
  simp [col,turn,last,through,Matrix.mul_apply,Fin.sum_univ_three,h.line,h.side.1,h.side.2,
    z,h.top.2,a,b,c,d,e,f,g,j,mul_comm (jump l)]

theorem strip {u : F2} {m k l : ℤ} {d e : Bool} (h : u ∈ H) (t : Index u m)
    (a : accepts (vec (generator (face d) k*u*generator (face e) l))) :
    Reach (through (last (middle d e u)) (-m) (signed d k) (signed e l)) := by
  change accepts (col (X (generator (face d) k*u*generator (face e) l))) at a
  rw [accepts_iff,X_mul,X_mul,frame,frame] at a
  have f : rot d * W (signed d k) * rot d * X u * (rot e * W (signed e l) * rot e) =
      rot d * (W (signed d k) * (middle d e u * W (signed e l))) * rot e := by
    simp only [middle,mul_assoc]
  rwa [f,col_rot,reach_rot,through_eq (axial_middle h t d e),reach_turn] at a

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
