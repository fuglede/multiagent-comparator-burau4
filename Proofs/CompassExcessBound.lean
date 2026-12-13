import Proofs.CompassExcessCharge

/-! Every letter of the opposite sign spends two units of degree beyond the signed count. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Excess
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading
noncomputable section

def gain (b : Bool) (w : Walk) := height b w - height b []
def excess (b d : Bool) (w : Walk) := gain b w - Parity.orient d (charge w)

def minority (d : Bool) (w : Walk) := (w.filter fun p => p.2 != d).length

variable {b d : Bool} {v w : Walk} {p q : Parity.Letter}

theorem count_exact (d : Bool) (w : Walk) :
    (w.length : ℤ)=Parity.orient d (charge w)+2*minority d w := by
  induction w with
  | nil => simp [minority,charge_nil,Parity.orient]
  | cons p w ih =>
    rw [charge_step]
    cases t : p.2 <;> cases d <;>
      simp [minority,t,Parity.orient,sign] at ih ⊢ <;> omega

theorem excess_exact (b d : Bool) (w : Walk) :
    excess b d w=gain b w-w.length+2*minority d w := by
  rw [excess,count_exact d w]; omega

theorem same_excess (e : output (Y v)=output (Y w)) (b d : Bool) :
    excess b d v=excess b d w := by
  rw [excess,gain,same_height e,charge_eq e]; rfl

theorem length_le (a : succeeds b w=true) : (w.length : ℤ) ≤ gain b w := by
  induction w with
  | nil => simp [gain]
  | cons p w ih =>
    have t := ih (succeeds_tail a)
    have h := rises a
    simp only [gain,List.length_cons,Nat.cast_succ] at t ⊢
    omega

theorem twice_le (a : succeeds b w=true) (d : Bool) :
    2*(minority d w : ℤ) ≤ excess b d w := by
  rw [excess_exact]; have := length_le a; omega

theorem affordable (a : succeeds b w=true) (d : Bool) : 0 ≤ excess b d w := by
  have := twice_le a d; omega



theorem step_exact (d : Bool) (p : Parity.Letter) (w : Walk) (b : Bool) :
    excess b d (p::w) = excess b d w +
      (height b (p::w)-height b w-1) + if p.2=d then 0 else 2 := by
  rw [excess,excess,charge_step,gain,gain]
  cases u : p.2 <;> cases d <;> simp [sign,Parity.orient] <;> omega

theorem suffix_bound (a : succeeds b (p::w)=true) (d : Bool) :
    excess b d w ≤ excess b d (p::w) := by
  rw [step_exact]
  have := rises a; split <;> omega

theorem cost (a : succeeds b (p::w)=true) (t : p.2≠d) :
    height b (p::w)-height b w+1 ≤ excess b d (p::w) := by
  rw [step_exact,ite_eq_right t]
  have := affordable (succeeds_tail a) d
  omega

theorem forced (a : succeeds b (p::w)=true) (h : excess b d (p::w)<2) : p.2=d := by
  by_contra t
  have := cost a t; have := rises a; omega

theorem all_like (a : succeeds b w=true) (h : excess b d w<2) : ∀ p ∈ w, p.2=d := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.forall_mem_cons]
    exact ⟨forced a h,ih (succeeds_tail a) (lt_of_le_of_lt (suffix_bound a d) h)⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Excess
