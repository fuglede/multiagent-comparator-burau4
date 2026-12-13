import Proofs.CompassNinePair

/-! A monomial shift between columns preserves the projective
state and adds four times its exponent to the integer total. -/
namespace Burau4.Compass.Nine
open Polynomial OpenSlot
noncomputable section

variable {u v : List Bool} {a : ℕ}

theorem jet_pow (n : ℕ) : jet (X^n) = (n : K) * ev (X^n) := by
  simpa only [phase,List.length_nil,pow_zero,map_one,one_mul] using jet_phase [] n

theorem col_shift (he : rightSide u = (X^a : ℤ[X]) • rightSide v) :
    base u = scale (ev (X^a)) (base v) ∧
    diff u = scale (ev (X^a)) (scale (a : K) (base v) + diff v) := by
  simp [base,diff,col,scale,he,jet_mul,jet_pow]
  (repeat' apply And.intro) <;> ring

theorem compare (he : rightSide u = (X^a : ℤ[X]) • rightSide v) :
    state u = state v ∧ total u = total v + 4*(a : ℤ) := by
  obtain ⟨x,y,hx,hb,ht⟩ := orbit u
  obtain ⟨p,q,hp,hc,hs⟩ := orbit v
  obtain ⟨hu,hv⟩ := col_shift he
  have hh := congrArg (scale y) (hb.symm.trans hu)
  rw [hc,scale_scale,scale_scale,scale_scale,mul_comm y x,hx] at hh
  have hi (A : V) : scale 1 A = A := by simp [scale]
  rw [hi] at hh
  obtain ⟨hl,hm⟩ := distinguish hh
  have hq : y * ev (X^a) = q := by
    calc
      _ = y * ev (X^a) * p * q := by rw [mul_assoc _ p,hp,mul_one]
      _ = q := by rw [hm,one_mul]
  rw [hv,hl,inner_scale,← mul_assoc,hq,inner_add,inner_scale,hc,inner_scale,norm_rep,
    mul_add,tr_add,hs] at ht
  have hg : q * ((a : K) * (p * 2)) = (a : K)*2 := by
    rw [mul_left_comm,← mul_assoc q p,mul_comm q,hp,one_mul]
  rw [hg,tr_scalar] at ht
  exact ⟨hl,by omega⟩

end
end Burau4.Compass.Nine
