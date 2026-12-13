import Proofs.CompassPivotCounts

/-! On closed paths the normalized trace is preserved, and the change in each letter count is half the change in length. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


theorem det_gauge (a : Bool) : (gauge a).det ≠ 0 := by
  cases a <;> simp [gauge,det_fin_three]

theorem EquivAt.trace_eq {a : Bool} {u v : List Bool} (h : EquivAt a a u v) :
    unit v * (pencil u).trace = unit u * (pencil v).trace := by
  have he : (unit v • pencil u) * gauge a = gauge a * (unit u • pencil v) := by
    apply smul_right_injective PM (cost_ne a)
    dsimp only
    rw [smul_mul_assoc,mul_smul_comm,← mul_smul,← mul_smul,mul_comm (axisCost _),
      mul_comm (axisCost _)]
    exact h
  simpa only [trace_smul,smul_eq_mul] using trace_move he (det_gauge a)

variable {a : Bool} {l : List Leg}

def circuit (a : Bool) (l : List Leg) := stop a l = a

theorem circuit_iff (a : Bool) (l : List Leg) :
    circuit a l ↔ Closed (read a l) := by
  rw [circuit,closed_iff (some a),ending,Option.some.injEq]

theorem circuit.other (h : circuit a l) : circuit (!a) (l.map Pivot.other) := by
  rw [circuit,stop_other,show stop a l = a from h]

theorem circuit.change_closed (h : circuit a l) : Closed (change a l) :=
  (circuit_iff _ _).mp h.other

theorem circuit.shift (h : circuit a l) :
    (change a l).length + 2 * (read a l).count false =
      (read a l).length + 2 * (change a l).count false ∧
    high (change a l) + (read a l).count false = high (read a l) + (change a l).count false := by
  have he := drift a l
  rw [show stop a l = a from h] at he
  have := counts (read a l)
  have := counts (change a l)
  unfold high
  omega

theorem circuit.trace (h : circuit a l) :
    (pencil (read a l)).trace = X^high (read a l) ↔
      (pencil (change a l)).trace = X^high (change a l) := by
  have hh := changed a l
  rw [show stop a l = a from h] at hh
  have he := hh.trace_eq
  have hs : (-1 : ℤ)^(read a l).length = (-1 : ℤ)^(change a l).length := by
    have hu := congrArg (fun k : ℕ => (-1 : ℤ)^k) h.shift.1
    simp [pow_add,pow_mul] at hu
    exact hu.symm
  have hu : unit (change a l) * X^high (read a l) = unit (read a l) * X^high (change a l) := by
    rw [unit,unit,phase,phase,hs,mul_assoc,mul_assoc,← pow_add,← pow_add]
    congr 2
    have := h.shift.2
    omega
  rw [← mul_right_inj' (unit_ne (change a l)),he,hu,mul_right_inj' (unit_ne _)]


theorem circuit.square (h : circuit a l) (ho : (read a l).length % 2 = 1) :
    Square (read a l) ↔ Square (change a l) := by
  have he := h.shift.1
  have hv : (change a l).length % 2 = 1 := by omega
  have hu := (circuit_iff _ _).mp h
  have ht := h.trace
  rw [trace_iff hu ho,trace_iff h.change_closed hv] at ht
  exact ⟨fun hs => ⟨h.change_closed,by omega,ht.mp hs.eq⟩,
    fun hs => ⟨hu,by omega,ht.mpr hs.eq⟩⟩

theorem circuit.minimum (h : circuit a l) (ho : (read a l).length % 2 = 1)
    (hs : Square (read a l)) (hm : Shortest (read a l)) :
    l.count .long ≤ l.count .short := by
  have := h.shift.1
  have := length_change a l
  have := hm _ ((h.square ho).mp hs) (by omega)
  omega

theorem cycle_parse {u : List Bool} (hc : Closed u) (a : Bool) :
    read a (legs a u) = u ∧ circuit a (legs a u) := by
  have he : read a (legs a u) = u := by
    simp [read_parse,endPad,(closed_iff _ _).mp hc]
  exact ⟨he,by rwa [circuit_iff,he]⟩

theorem cycle_test {u : List Bool} (hs : Square u) (ho : u.length % 2 = 1)
    (hm : Shortest u) (a : Bool) :
    (legs a u).count .long ≤ (legs a u).count .short := by
  obtain ⟨he,h⟩ := cycle_parse hs.closed a
  exact h.minimum (by rwa [he]) (by rwa [he]) (by rwa [he])
end
end Burau4.Compass.Pivot
