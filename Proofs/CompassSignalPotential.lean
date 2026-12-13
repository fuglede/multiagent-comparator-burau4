import Proofs.CompassSignalExact

/-! Sum the least quadratic cost over the oriented height interval. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

def Curve.prev (t : Curve) : Curve :=
  ⟨t.u-t.v+t.w,t.v-t.w,t.w,-t.alt,-t.x-t.y,t.x⟩

@[simp] theorem Curve.next_prev (t : Curve) : t.next.prev = t := by
  cases t; simp [Curve.next,Curve.prev]; omega

@[simp] theorem Curve.prev_next (t : Curve) : t.prev.next = t := by
  cases t; simp [Curve.next,Curve.prev]

def center (D : ℤ) (t : Curve) : ℤ := (2*t.head+D) / (2*D)

theorem center_bound {D : ℤ} (hD : 0 < D) (t : Curve) :
    -D < 2*(D * center D t - t.head) ∧ 2*(D * center D t - t.head) ≤ D := by
  have hp : 0 < 2*D := by omega
  have h := Int.emod_add_mul_ediv (2*t.head+D) (2*D)
  have he := Int.emod_nonneg (2*t.head+D) hp.ne'
  have hu := Int.emod_lt_of_pos (2*t.head+D) hp
  unfold center
  constructor <;> linarith

def rate (D : ℤ) (t : Curve) (i : ℤ) := 3 * (4*D*i^2-2*t.bias.head*i)
def best (D : ℤ) (t : Curve) := rate D t (center D t)

theorem minimum_rate {D : ℤ} (hD : 0 < D) (t : Curve) (i : ℤ) :
    best D t ≤ rate D t i ∧ (best D t = rate D t i → i = center D t) := by
  obtain ⟨a,b⟩ := nearest hD (center_bound hD t) i
  rw [best,rate,rate,bias_head]
  exact ⟨by omega,fun he => (b (by omega)).symm⟩

def above (D : ℤ) : Curve → ℕ → ℤ
  | _, 0 => 0
  | t, n+1 => best D t + above D t.next n

def below (D : ℤ) : Curve → ℕ → ℤ
  | _, 0 => 0
  | t, n+1 => below D t.prev n - best D t.prev

def potential (D : ℤ) (t : Curve) (n : ℤ) := above D t n.toNat + below D t (-n).toNat

theorem potential_zero (D : ℤ) (t : Curve) : potential D t 0 = 0 := rfl

theorem potential_up (D : ℤ) (t : Curve) (n : ℤ) :
    potential D t (n+1) = best D t + potential D t.next n := by
  unfold potential
  by_cases hn : 0 ≤ n
  · rw [show (n+1).toNat = n.toNat+1 by omega,above,add_assoc,
      show (-n).toNat = (-(n+1)).toNat by omega,show (-(n+1)).toNat = 0 by omega,below,below]
  · rw [show (-n).toNat = (-(n+1)).toNat+1 by omega,below,Curve.next_prev,
      show n.toNat = 0 by omega,show (n+1).toNat = 0 by omega,above,above]
    omega

theorem potential_down (D : ℤ) (t : Curve) (n : ℤ) :
    potential D t (n-1) = potential D t.prev n - best D t.prev := by
  have h := potential_up D t.prev (n-1)
  rw [sub_add_cancel,Curve.prev_next] at h
  omega

def bill (D : ℤ) (t : Curve) (w : Walk) :=
  12*D*energy w - 2*evaluate t.bias (count w)

theorem bill_up (D i : ℤ) (t : Curve) (w : Walk) :
    bill D t ((i,true)::w) = rate D t (i+2*(count w).a) + bill D t.next w := by
  rw [bill,bill,count,energy,evaluate_up,bias_next,rate]
  ring

theorem bill_down (D i : ℤ) (t : Curve) (w : Walk) :
    bill D t ((i,false)::w) = bill D t.prev w - rate D t.prev (-i+2*(count w).a) := by
  have h := bill_up D i t.prev ((i,false)::w)
  rw [Curve.prev_next,count,show i + 2*(down i (count w)).a = -i + 2*(count w).a by
    simp [down]; ring] at h
  have he : bill D t.prev ((i,true)::(i,false)::w) = bill D t.prev w := by
    rw [bill,bill,count,count,up_down,energy,energy,count]
    simp only [down]; ring
  rw [he] at h
  omega

end
end Burau4.Compass.Signal
