import Proofs.CompassCycle

/-! Exchanging directions is Laurent inversion and a coordinate swap.
It preserves the square test without reversing the order of the steps. -/
namespace Burau4.Compass
open LaurentPolynomial Polynomial
noncomputable section

def flip (l : List Bool) := l.map (!·)

private def swap : M := !![1,0,0;0,0,1;0,1,0]

private def other : PM →+* M := (invert.toRingHom.comp incl).mapMatrix

private theorem other_step (d : Bool) : other (step X d) = step z d := by
  change (step X d).map (invert.toRingHom.comp incl) = _
  have e : invert u = z := by simp [u,z,t]
  apply Matrix.ext
  intro i j
  cases d <;> fin_cases i <;> fin_cases j <;> simp [step,incl_X,e]

private theorem swap_step (d : Bool) :
    liftP (step X (!d)) * swap = u • (swap * other (step X d)) := by
  rw [lift_step,other_step]
  cases d <;> simp [step,swap,uz,mul_sub] <;> ring

private theorem swap_pencil (l : List Bool) :
    liftP (pencil (flip l)) * swap = u^l.length • (swap * other (pencil l)) := by
  induction l with
  | nil => simp [flip,pencil]
  | cons d l ih =>
    rw [show flip (d::l) = (!d)::flip l from rfl,pencil_cons,pencil_cons,map_mul,mul_assoc,
        ih,mul_smul_comm,← mul_assoc,swap_step,smul_mul_assoc,map_mul,mul_assoc,
        List.length_cons,pow_succ,mul_smul]

private theorem other_scalar (n : ℕ) : other (scalar n) = z^n • (1 : M) := by
  change (scalar n).map (invert.toRingHom.comp incl) = _
  have e : invert u = z := by simp [u,z,t]
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [h,scalar,incl_X,e]

private theorem lift_scalar (n : ℕ) : liftP (scalar n) = u^n • (1 : M) := by
  change (scalar n).map incl = _
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [h,scalar,incl_X]

theorem flip_scalar {l : List Bool} {a : ℕ} (h : pencil l = scalar a) (ha : a ≤ l.length) :
    pencil (flip l) = scalar (l.length-a) := by
  have he := swap_pencil l
  have hu : u^l.length * z^a = u^(l.length-a) := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel ha,pow_add]
    rw [mul_assoc,← mul_pow,uz,one_pow,mul_one]
  rw [h,other_scalar,mul_smul_comm,mul_one,← mul_smul,hu] at he
  have hs : swap*swap = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [swap]
  apply lift_injective
  rw [lift_scalar,← hs,← smul_mul_assoc,← he,mul_assoc,hs,mul_one]

theorem Square.flip_dir {l : List Bool} (h : Square l) : Square (flip l) := by
  have hh : (flip l).length = l.length := List.length_map _
  have hc := h.closed
  have hc' : (flip l).count true + l.count true = l.length := by
    simpa [back,flip,List.map_reverse] using count_back l
  unfold Closed at hc
  refine ⟨?_,by rw [hh]; exact h.nonempty,?_⟩
  · unfold Closed; omega
  · have he := flip_scalar (l := l++l) (a := high l*2)
      (by rw [pencil_append,← pow_two,h.eq]) (by rw [List.length_append]; unfold high; omega)
    rw [show flip (l++l) = flip l ++ flip l from List.map_append,pencil_append,← pow_two,
      show (l++l).length-high l*2 = high (flip l)*2 by rw [List.length_append]; unfold high; omega] at he
    exact he

theorem Square.rev {l : List Bool} (h : Square l) : Square l.reverse := by
  simpa [flip,back,List.map_map,Function.comp_def] using h.backwards.flip_dir


theorem flip_corner (l : List Bool) :
    pencil (flip l) 0 0 = 0 ↔ pencil l 0 0 = 0 := by
  have he := congrArg (fun Z : M => Z 0 0) (swap_pencil l)
  have he' : incl (pencil (flip l) 0 0) = u^l.length * invert (incl (pencil l 0 0)) := by
    change ((pencil (flip l)).map incl * swap) 0 0 =
      (u^l.length • (swap * (pencil l).map (invert.toRingHom.comp incl))) 0 0 at he
    simpa [swap,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct] using he
  have hn : u ≠ 0 := left_ne_zero_of_mul_eq_one uz
  have hi (p : ℤ[X]) : incl p = 0 ↔ p = 0 :=
    (map_eq_zero_iff incl incl_injective)
  rw [← hi,he',mul_eq_zero,or_iff_right (pow_ne_zero _ hn)]
  simp [hi]

end
end Burau4.Compass
