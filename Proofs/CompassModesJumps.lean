import Proofs.CompassModesReset

/-! Four ordinary transitions and the resetting property of all distant jumps. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {q : Modulus} {v : Col} {f g p h k i j a b : ℤ}
variable {n : ℕ}

theorem Bounds.far (e : Bounds v i j) (h : 3≤|k|) (d : Bool)
    (l : 4≤n) (m : q.val ∣ (n:ℤ)) : Full q (Col.run n (pivot d k v)) := by
  have a := e.xy
  have b := e.yx
  rw [abs_eq_max_neg] at h
  by_cases z : k<0
  · cases d
    · apply left_run (i:= -k+i) _ _ _ l m
      · exact e.x.shift _
      · exact (e.y.cap.shift k).mono (by omega)
      exact e.cx.mono (by omega)
    apply left_run (i:= -k+j) _ _ _ l m
    · exact e.y.shift _
    · exact (e.x.cap.shift k).mono (by omega)
    exact e.cy.mono (by omega)
  cases d
  · apply right_full (i:=k+j) _ _ _ l m
    · exact e.y.shift _
    · exact (e.x.cap.shift (-k)).mono (by omega)
    exact e.cy.mono (by omega)
  apply right_full (i:=k+i) _ _ _ l m
  · exact e.x.shift _
  · exact (e.y.cap.shift (-k)).mono (by omega)
  exact e.cx.mono (by omega)

theorem Bounds.close (e : Bounds v i j) (l : 4≤n) :
    Safe (Col.run n (pivot false 2 v)) := by
  have a := e.xy
  apply right_run (i:=2+j) _ _ _ l
  · exact e.y.shift _
  · exact (e.x.cap.shift (-2)).mono (by omega)
  exact e.cy.mono (by omega)

theorem Safe.reg (e : Safe v) : ∃ h, Col.Regular v h := by
  obtain ⟨_,_,_,_,a,b⟩ := e
  exact ⟨_,a.reg (by omega)⟩

theorem Safe.left (e : Safe v) (l : 4≤n) (m : q.val ∣ (n:ℤ)) :
    Full q (Col.run n (pivot false (-2) v)) := by
  obtain ⟨h,r⟩ := e.reg
  apply left_run (i:=2+h) _ _ _ l m
  · simp only [pivot,Bool.false_eq_true,ite_false,change,swap,neg_neg]; exact r.x.shift _
  · exact (r.y.shift (-2)).mono (by omega)
  exact r.c.cap.mono (by omega)

theorem Safe.right (e : Safe v) (l : 4≤n) (m : q.val ∣ (n:ℤ)) :
    Full q (Col.run n (pivot true 2 v)) := by
  obtain ⟨h,r⟩ := e.reg
  apply right_full (i:=2+h) _ _ _ l m
  · exact r.x.shift _
  · exact (r.y.shift (-2)).mono (by omega)
  exact r.c.cap.mono (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
