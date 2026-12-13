import Proofs.CompassMiddleOrbit

/-! In the fibre at identity, the last coordinate line detects the axis in the image. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate NormalizedReflectionFrame
variable {x : F2}

theorem axis_of_line (e : V x=1) (a : (tailCol x).x=0) (b : (tailCol x).y=0) :
    ∃ k : ℤ, X x = X (axisGen^k) := by
  change X x 0 2 = 0 at a
  change X x 1 2 = 0 at b
  have hn : X x 2 2 ≠ 0 := (tail_orbit x).ne
  have hs : Sides.S ≠ 0 := by
    intro h
    have := congrArg (mom 0) h
    simp [Sides.S,mom_t] at this
  have z (i : Fin 3) (hi : i≠2) : X x 2 i=0 := by
    simpa [a,b,hs,hn] using col_pair x i hi
  have u := z 0 (by decide)
  have v := z 1 (by decide)
  have n := balance_vec x
  simp [balance,Incidence.vec,u,sq] at n
  have l : X x 1 0 = 0 := by
    rcases EdgePlane.unit_two_axis (X x 0 0) (X x 1 0)
      (by linear_combination -n) with t|t
    · exact t.1
    exact (nonzero_of_base e t.1).elim
  have h := (form_det x).1
  change MatrixAnisotropyBridge.adj invert.toRingEquiv (folded x).val *
    form * (folded x).val = form at h
  have p := congrArg (fun A : M => A 0 1) h
  simp [form,MatrixAnisotropyBridge.adj,Matrix.mul_apply,Fin.sum_univ_three] at p
  have g : X x 0 1=0 := by
    have g := congrArg TurnDegrees.twist p
    have l' : TurnDegrees.twist ((folded x).val 1 0)=0 := l
    have u' : TurnDegrees.twist ((folded x).val 2 0)=0 := u
    have hn' : TurnDegrees.twist ((folded x).val 0 0)≠0 := nonzero_of_base e
    simpa [X,Pole.twist_bar,l',u',hn'] using g
  apply diagonal_axis (d:=fun i => X x i i)
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [a,b,u,v,l,g]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
