import Proofs.CompassPivotLocal

/-! Clear the two gauge denominators and normalize a word by its sign and Q count. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

def unit (w : List Bool) : ℤ[X] := phase w (w.count false)

theorem unit_append (u v : List Bool) : unit (u++v) = unit u * unit v := by
  simp [unit,phase,pow_add]
  ring

theorem unit_ne (w : List Bool) : unit w ≠ 0 := by
  simp [unit,phase]

theorem cost_ne (a : Bool) : axisCost a ≠ 0 := by cases a <;> simp [axisCost]

def EquivAt (a b : Bool) (u v : List Bool) :=
  (unit v * axisCost a) • (pencil u * gauge b) =
    (unit u * axisCost b) • (gauge a * pencil v)

variable {a b c : Bool} {u v r t : List Bool}

theorem EquivAt.append (h : EquivAt a b u v) (g : EquivAt b c r t) :
    EquivAt a c (u++r) (v++t) := by
  rw [EquivAt,pencil_append,pencil_append,unit_append,unit_append]
  apply smul_right_injective PM (cost_ne b)
  dsimp only
  rw [← mul_smul,show axisCost b * (unit v * unit t * axisCost a) =
      unit v * axisCost a * (unit t * axisCost b) by ring,mul_smul,mul_assoc,
    ← mul_smul_comm,g,mul_smul_comm,← mul_assoc,smul_comm (unit v * axisCost a),← smul_mul_assoc,h,
    smul_mul_assoc,mul_assoc,← mul_smul,← mul_smul,
    show unit r * axisCost c * (unit u * axisCost b) =
      axisCost b * (unit u * unit r * axisCost c) by ring]

theorem EquivAt.nil (a : Bool) : EquivAt a a [] [] := by simp [EquivAt,pencil]

theorem EquivAt.direct (a : Bool) : EquivAt a (!a) [a] [a,a] := by
  cases a
  · simp [EquivAt,unit,phase,axisCost,pencil,← pow_two,direct_q]
  · simpa [EquivAt,unit,phase,axisCost,pencil,← pow_two] using direct_p

theorem EquivAt.bend (a : Bool) : EquivAt a a [!a,a] [a,!a] := by
  simp [EquivAt,pencil,unit,phase,Pivot.bend]


theorem EquivAt.reverse (h : EquivAt a b u v) : EquivAt (!a) (!b) v u := by
  have he := congrArg (fun Z => gauge (!a) * Z * gauge (!b)) h
  change gauge (!a) * (_ • (_ * _)) * gauge (!b) =
    gauge (!a) * (_ • (_ * _)) * gauge (!b) at he
  rw [mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,← mul_assoc,
    ← mul_assoc (gauge (!a)),show gauge (!a) * gauge a = (X : ℤ[X]) • (1 : PM) by
      simpa using gauge_mul (!a),smul_mul_assoc,one_mul,smul_mul_assoc,mul_assoc,gauge_mul,
    mul_smul_comm,mul_one,smul_comm _ (X : ℤ[X]),smul_comm _ (X : ℤ[X])] at he
  have ht := smul_right_injective PM (X_ne_zero (R := ℤ)) he
  unfold EquivAt
  apply smul_right_injective PM (mul_ne_zero (cost_ne a) (cost_ne b))
  have hu (d : Bool) : axisCost d * axisCost (!d) = X := by cases d <;> simp [axisCost]
  dsimp only
  rw [← mul_smul,← mul_smul,show axisCost a * axisCost b * (unit u * axisCost (!a)) =
      (axisCost a * axisCost (!a)) * (unit u * axisCost b) by ring,
    show axisCost a * axisCost b * (unit v * axisCost (!b)) =
      (axisCost b * axisCost (!b)) * (unit v * axisCost a) by ring,
    hu,hu,mul_smul,mul_smul X,ht]

theorem EquivAt.double (a : Bool) : EquivAt a (!a) [!a,!a] [!a] := by
  simpa using (EquivAt.direct (!a)).reverse
end
end Burau4.Compass.Pivot
