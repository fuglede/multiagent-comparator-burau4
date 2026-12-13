import Proofs.CompassRound

/-! Entrywise arithmetic for the exponent estimates. Each copy
of a fixed step costs one unit, each projector costs two. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def NearM (A N D : ℕ) (U V : PM) := ∀ i j, Near A N D (U i j) (V i j)

variable {A N D E : ℕ} {p q : ℤ[X]} {U V W Z : PM}

theorem NearM.weaken (h : NearM A N D U V) (hd : D ≤ E) : NearM A N E U V :=
  fun i j => (h i j).weaken hd

theorem NearM.one : NearM A N D 1 1 := by
  intro i j
  rw [Matrix.one_apply]
  split <;> first | exact Near.one | exact Near.zero

theorem NearM.add (h : NearM A N D U V) (g : NearM A N D W Z) :
    NearM A N D (U+W) (V+Z) := fun i j => (h i j).add (g i j)

theorem NearM.sub (h : NearM A N D U V) (g : NearM A N D W Z) :
    NearM A N D (U-W) (V-Z) := fun i j => (h i j).sub (g i j)

theorem NearM.neg (h : NearM A N D U V) : NearM A N D (-U) (-V) :=
  fun i j => (h i j).neg

theorem NearM.mul (h : NearM A N D U V) (g : NearM A N E W Z) :
    NearM A N (D+E) (U*W) (V*Z) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_three]
  exact (((h i 0).mul (g 0 j)).add ((h i 1).mul (g 1 j))).add ((h i 2).mul (g 2 j))

theorem Near.smul (h : Near A N D p q) (g : NearM A N E U V) :
    NearM A N (D+E) (p • U) (q • V) := fun i j => h.mul (g i j)

theorem NearM.trace (h : NearM A N D U V) :
    Near A N D U.trace V.trace := by
  simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply]
  exact ((h 0 0).add (h 1 1)).add (h 2 2)

theorem Near.disc (h : Near A N D X X) :
    Near A N (2*D) disc disc := by
  rw [Compass.disc,pow_two,two_mul]
  exact ((Near.one.sub h).weaken (by omega)).add (h.mul h)

theorem Near.scalar_one (h : Near A N D p q) : NearM A N D (p • (1 : PM)) (q • (1 : PM)) :=
  Nat.add_zero D ▸ h.smul (NearM.one (D := 0))

theorem Near.step (h : Near A N D X X) (d : Bool) :
    NearM A N D (step X d) (step X d) := by
  have ha := Near.one.neg.sub h
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;>
    first | exact ha | exact h | exact h.neg | exact Near.one | exact Near.one.neg | exact Near.zero

theorem Near.power (h : Near A N D X X) (d : Bool) (n : ℕ) :
    NearM A N (n*D) (pencil (List.replicate n d)) (pencil (List.replicate n d)) := by
  induction n with
  | zero => exact NearM.one
  | succ n ih =>
    rw [List.replicate_succ,pencil_cons,Nat.succ_mul,add_comm]
    exact (h.step d).mul ih

theorem Near.lines (h : Near A N D X X) :
    NearM A N (2*D) projector projector ∧ NearM A N (2*D) qLine qLine := by
  have hx := h.weaken (show D ≤ 2*D by omega)
  have hy : Near A N (2*D) (X^2) (X^2) := by rw [pow_two,two_mul]; exact h.mul h
  unfold qLine
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact hx | exact hx.neg | exact hy | exact hy.neg | exact Near.one
  · apply NearM.neg
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact hx | exact hx.neg | exact hy.neg | exact Near.one | exact Near.one.neg

end
end Burau4.Compass
