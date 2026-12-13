import Proofs.CompassUnitDefect

/-! The inactive sum leads with a positive coefficient, two or more places ahead of the active sum. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess
noncomputable section

def aligned (y : R) (h s : ℤ) := y=0 ∨ Mark (T s*y) h (-1)

structure Shape (v : Col) (h s j : ℤ) : Prop where
  c : Mark v.c h 1
  y : aligned v.y h s
  lead : PosAt (T s*v.y+v.c) j
  behind : Col.Cap (v.x+v.c) (j-2)

def Ordered (v : Col) (h : ℤ) := ∃ s j, Shape v h s j

variable {v : Col} {h s j i k : ℤ} {y : R}

theorem aligned.cap (a : aligned y h s) : Col.Cap (T s*y) h := by
  rcases a with rfl|a
  · rw [mul_zero]; exact cap_zero _
  exact a.cap

theorem aligned.move (a : aligned y h s) (k : ℤ) :
    aligned (T (-k)*y) (h+1) (1+(s+k)) := by
  rcases a with rfl|a
  · left; rw [mul_zero]
  right
  rw [← mul_assoc,← T_add,show 1+(s+k)+ -k=1+s by omega,T_add,mul_assoc,add_comm h 1]
  exact a.shift 1

theorem Shape.le (a : Shape v h s j) : j≤h :=
  a.lead.peak.le (a.y.cap.add a.c.cap le_rfl le_rfl)

theorem Shape.x (a : Shape v h s j) : Mark v.x h (-1) := by
  have z : Mark (-v.c) h (-1) := ⟨a.c.cap.neg,by simp [a.c.coeff]⟩
  have t := smaller z a.behind (by have := a.le; omega)
  rw [add_comm,add_neg_cancel_right] at t
  exact t

theorem Shape.active (a : Shape v h s j) : aligned v.x h 0 := by
  right; rw [T_zero,one_mul]; exact a.x

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
