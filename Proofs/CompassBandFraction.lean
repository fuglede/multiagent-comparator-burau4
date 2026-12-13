import Proofs.CompassBandDouble

/-! A variable denominator in the rounding test, based on the height moment of the squares. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

structure Scale where
  den : ℤ
  inc : ℤ
  num : Curve

def Scale.next (u : Scale) : Scale := ⟨u.den+u.inc,u.inc,u.num.next⟩
def Scale.prev (u : Scale) : Scale := ⟨u.den-u.inc,u.inc,u.num.prev⟩

@[simp] theorem Scale.next_prev (u : Scale) : u.next.prev = u := by
  cases u; simp [Scale.next,Scale.prev]

@[simp] theorem Scale.prev_next (u : Scale) : u.prev.next = u := by
  cases u; simp [Scale.next,Scale.prev]

def Scale.low (u : Scale) := best u.den u.num
def Scale.extra (u : Scale) (i : ℤ) := rate u.den u.num i - u.low
def Scale.round (u : Scale) := center u.den u.num

theorem Scale.extra_eq (u : Scale) : u.extra u.round = 0 := by
  simp [Scale.extra,Scale.round,Scale.low,best]

theorem Scale.minimum (u : Scale) (h : 0 < u.den) (i : ℤ) :
    0 ≤ u.extra i ∧ (u.extra i = 0 → i = u.round) := by
  obtain ⟨a,b⟩ := minimum_rate h u.num i
  exact ⟨sub_nonneg.mpr a,fun he => b (sub_eq_zero.mp he).symm⟩

def hiCost : Scale → ℕ → ℤ
  | _, 0 => 0
  | u, n+1 => u.low + hiCost u.next n

def loCost : Scale → ℕ → ℤ
  | _, 0 => 0
  | u, n+1 => loCost u.prev n - u.prev.low

def totalCost (u : Scale) (n : ℤ) := hiCost u n.toNat + loCost u (-n).toNat

theorem totalCost_zero (u : Scale) : totalCost u 0 = 0 := rfl

theorem totalCost_up (u : Scale) (n : ℤ) :
    totalCost u (n+1) = u.low + totalCost u.next n := by
  unfold totalCost
  by_cases hn : 0 ≤ n
  · rw [show (n+1).toNat = n.toNat+1 by omega,hiCost,add_assoc,
      show (-n).toNat = (-(n+1)).toNat by omega,show (-(n+1)).toNat = 0 by omega,loCost,loCost]
  · rw [show (-n).toNat = (-(n+1)).toNat+1 by omega,loCost,Scale.next_prev,
      show n.toNat = 0 by omega,show (n+1).toNat = 0 by omega,hiCost,hiCost]
    omega

theorem totalCost_down (u : Scale) (n : ℤ) :
    totalCost u (n-1) = totalCost u.prev n - u.prev.low := by
  have h := totalCost_up u.prev (n-1)
  rw [sub_add_cancel,Scale.prev_next] at h
  omega

def excessCost (u : Scale) (w : Walk) :=
  bill u.den u.num w + 12*u.inc*weighted w - totalCost u (heightSum w)

theorem excessCost_zero {w : Walk} (h : run w = 1) (u : Scale) : excessCost u w = 0 := by
  obtain ⟨hn,hs⟩ := closed h
  simp [excessCost,bill,hn,hs,zero_energy h,zero_weighted h,start,evaluate,totalCost_zero]

theorem extra_up (u : Scale) (i : ℤ) (w : Walk) :
    excessCost u ((i,true)::w) = excessCost u.next w + u.extra (i+2*(count w).a) := by
  rw [excessCost,bill_up,weighted,heightSum,totalCost_up,excessCost]
  simp only [Scale.extra,Scale.low,Scale.next,bill]
  ring

theorem extra_down (u : Scale) (i : ℤ) (w : Walk) :
    excessCost u ((i,false)::w) = excessCost u.prev w - u.prev.extra (-i+2*(count w).a) := by
  rw [excessCost,bill_down,weighted,heightSum,totalCost_down,excessCost]
  simp only [Scale.extra,Scale.low,Scale.prev,bill,energy,rate]
  ring

end
end Burau4.Compass.Signal.Band
