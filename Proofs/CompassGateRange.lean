import Proofs.CompassGateBar

/-! The transverse entries have widths W, W+1, W−1 and W. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem front_range {w : List ℤ} (t : 0 ∉ w) :
    ∃ h l : ℤ, EndsPair (front w 1 1,front w 2 1) h (l-1) 1 ∧
      EndsPair (front w 1 2,front w 2 2) h l 1 ∧ 2 ≤ h+l ∧ (w≠[] → 5 ≤ h+l) := by
  induction w with
  | nil =>
    obtain ⟨a,b,c,d⟩ := ends_reflection
    rw [front,blocks,mul_one]
    exact ⟨1,1,⟨a,c⟩,⟨b,d⟩,by decide,by simp⟩
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at t
    obtain ⟨h,m,a,b,c,_⟩ := ih t.2
    have d : i≠0 := Ne.symm t.1
    have f (j : Fin 3) : (front (i::l) 1 j,front (i::l) 2 j) =
        mirror (turn i (front l 1 j,front l 2 j)) := by
      change ((refl*(diagonalStep i * front l)) 1 j, (refl*(diagonalStep i * front l)) 2 j) = _
      simp [mirror,turn,Matrix.mul_apply,Fin.sum_univ_three,refl,diagonalStep]
    rw [f,f]
    refine ⟨_,_,?_,b.step d (by omega),by omega,by omega⟩
    convert a.step d (by omega) using 1
    omega

theorem step_entries (i j : ℤ) (D : M) : (diagonalStep i * D * diagonalStep j) 1 1 = T i * D 1 1 * T j ∧
      (diagonalStep i * D * diagonalStep j) 1 2 = T i * D 1 2 ∧
      (diagonalStep i * D * diagonalStep j) 2 1 = D 2 1 * T j ∧
      (diagonalStep i * D * diagonalStep j) 2 2 = D 2 2 := by simp [diagonalStep]

def Wide (a b c d : R) :=
  width a=width d ∧ width b=width d+1 ∧ width c=width d-1 ∧ 5 ≤ width d

theorem Stage.range {A : M} (h : Stage A) (u : A 1 2≠0 ∨ A 2 1≠0)
    (e : mom 0 (A 2 2) = 1) : Wide (A 1 1) (A 1 2) (A 2 1) (A 2 2) := by
  rcases h with ⟨i,rfl⟩|⟨i,j,w,t,rfl⟩
  · simp [diagonalStep] at u
  have hw : w≠[] := by
    rintro rfl
    simp [front,blocks,diagonalStep,refl,massP] at e
  obtain ⟨n,m,a,b,_,g⟩ := front_range t
  have p := (measure (((ends_T i).mul a.fst).mul (ends_T j))).2.1
  have q := (measure ((ends_T i).mul b.fst)).2.1
  have r := (measure (a.snd.mul (ends_T j))).2.1
  have s := (measure b.snd).2.1
  obtain ⟨z1,z2,z3,z4⟩ := step_entries i j (front w)
  rw [z1,z2,z3,z4,Wide,p,q,r,s]
  have := g hw
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
