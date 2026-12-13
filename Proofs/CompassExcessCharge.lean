import Proofs.CompassLeadingCut

/-! The signed number of letters can be read from just the output column at one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Excess
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading
noncomputable section

open NormalizedReflectionFrame

def charge (w : Walk) := -heightSum w

theorem charge_nil : charge []=0 := rfl
theorem charge_step (p : Parity.Letter) (w : Walk) :
    charge (p::w)=charge w+sign p.2 := by
  obtain ⟨i,_|_⟩ := p <;> simp [charge,heightSum,sign] <;> omega

theorem charge_column (w : Walk) :
    let A := V (exchange (Y w))
    A 0 2= -2 * charge w * (charge w + 1) ∧
    A 1 2= -2 * charge w * (charge w - 1) ∧
    A 2 2= 1 + 2 * charge w ^ 2 := by
  induction w with
  | nil => simp [show Y []=1 from map_one exchange,V_one,charge_nil]
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    dsimp only at ih ⊢
    rw [charge_step,Y_cons,generator,map_mul,map_mul,map_mul,map_zpow,map_zpow,map_zpow,
      exchange_b,exchange_a,V_mul,V_mul,V_mul,axis_value,axis_value,one_mul,mul_one]
    cases d <;> simp [sign,cross_V.1,cross_V.2,L,Linv,Matrix.mul_apply,Fin.sum_univ_three,
      ih.1,ih.2.1,ih.2.2] <;> refine ⟨?_,?_,?_⟩ <;> ring



theorem evaluated (w : Walk) :
    mom 0 (output (Y w)).x - mom 0 (output (Y w)).y = -4 * charge w := by
  obtain ⟨x,y,_⟩ := charge_column w
  change V (exchange (Y w)) 0 2 - V (exchange (Y w)) 1 2 = _
  rw [x,y]; ring

theorem charge_eq {v w : Walk} (e : output (Y v)=output (Y w)) : charge v=charge w := by
  have t := evaluated v
  rw [e,evaluated] at t
  omega

theorem charge_append (u v : Walk) : charge (u++v)=charge u+charge v := by
  induction u with
  | nil => simp [charge_nil]
  | cons p u ih => rw [List.cons_append,charge_step,charge_step,ih]; omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Excess
