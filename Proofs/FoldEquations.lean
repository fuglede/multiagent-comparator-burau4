import Proofs.FoldRigidity

/-! Any one-variable group word with folding coefficients and nonzero
exponent sum in its variable gives an injective map on the folding image. -/
namespace Burau4.FoldRigidity
open NormalizedReflectionFrame
noncomputable section

theorem mat_mul (x y : F) : mat (x*y) = mat x * mat y := by simp [mat]
theorem mat_one : mat 1 = 1 := by simp [mat]

variable {X Y : M} {n : ℤ}

theorem Combination.translate (h : Combination X n Y) (p q : F) :
    Combination X n (mat p * Y * mat q) := by
  induction h with
  | zero => simpa using Combination.zero (X := X)
  | single a b =>
    simpa only [mat_mul,mul_assoc] using Combination.single (X := X) (p*a) (b*q)
  | add _ _ h₁ h₂ => rw [mul_add,add_mul]; exact h₁.add h₂
  | neg _ ih => rw [mul_neg,neg_mul]; exact ih.neg

inductive Expression
  | const (x : F)
  | var
  | mul (u v : Expression)
  | inv (u : Expression)

namespace Expression

def fill : Expression → F → F
  | const c,_ => c
  | var,x => x
  | mul u v,x => u.fill x * v.fill x
  | inv u,x => (u.fill x)⁻¹

def weight : Expression → ℤ
  | const _ => 0
  | var => 1
  | mul u v => u.weight + v.weight
  | inv u => -u.weight

theorem difference (e : Expression) (x y : F) :
    Combination (mat x - mat y) e.weight (mat (e.fill x) - mat (e.fill y)) := by
  induction e with
  | const c => simpa [weight,fill] using Combination.zero (X := mat x - mat y)
  | var => simpa [weight,fill,mat_one] using Combination.single (X := mat x - mat y) 1 1
  | mul u v hu hv =>
    have h := (hu.translate 1 (v.fill x)).add (hv.translate (u.fill y) 1)
    simpa [fill,weight,mat_one,mat_mul,sub_mul,mul_sub] using h
  | inv u hu =>
    have h := (hu.translate (u.fill x)⁻¹ (u.fill y)⁻¹).neg
    rw [mul_sub,sub_mul,← mat_mul,inv_mul_cancel,mat_one,one_mul,mul_assoc,← mat_mul (u.fill y),mul_inv_cancel,mat_one,mul_one] at h
    simpa [fill,weight,mat_one,← mat_mul,mul_assoc] using h

theorem injective (e : Expression) (h : e.weight ≠ 0) {x y : F}
    (he : rho (foldFree (e.fill x)) = rho (foldFree (e.fill y))) :
    rho (foldFree x) = rho (foldFree y) := by
  have hh := e.difference x y
  have hm : mat (e.fill x) = mat (e.fill y) := congrArg Units.val he
  rw [hm,sub_self] at hh
  exact Units.ext (sub_eq_zero.mp (hh.rigid h))

def power : ℕ → Expression
  | 0 => const 1
  | n+1 => mul (power n) var

theorem fill_power (k : ℕ) (x : F) : (power k).fill x = x^k := by
  induction k <;> simp [fill,power, *,pow_succ]

theorem weight_power (k : ℕ) : (power k).weight = k := by
  induction k <;> simp [weight,power, *]

def conjugates : List (F × ℤ) → Expression
  | [] => const 1
  | (p,k)::l =>
    let e := if k < 0 then inv (power k.natAbs) else power k.natAbs
    mul (mul (mul (const p) e) (const p⁻¹)) (conjugates l)

theorem weight_conjugates (l : List (F × ℤ)) :
    (conjugates l).weight = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨p,k⟩
    cases k <;> simp [conjugates,weight,ih,weight_power,not_lt.mpr (Int.natCast_nonneg _)]
    omega

theorem fill_conjugates (l : List (F × ℤ)) (x : F) :
    (conjugates l).fill x = (l.map fun p => p.1*x^p.2*p.1⁻¹).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨p,k⟩
    cases k <;> simp [conjugates,fill,ih,fill_power,zpow_negSucc,not_lt.mpr (Int.natCast_nonneg _)]

end Expression

theorem unique_root {x y : F} {k : ℕ} (hk : k ≠ 0)
    (h : rho (foldFree x)^k = rho (foldFree y)^k) : rho (foldFree x) = rho (foldFree y) := by
  apply (Expression.power k).injective (by simp [Expression.weight_power,hk])
  simpa [Expression.fill_power] using h

theorem commute_of_pow {x y : F} {k : ℕ} (hk : k ≠ 0)
    (h : Commute (rho (foldFree x)^k) (rho (foldFree y))) :
    Commute (rho (foldFree x)) (rho (foldFree y)) := by
  have he : rho (foldFree (y*x*y⁻¹)) = rho (foldFree x) := by
    apply unique_root hk
    simp only [map_mul,map_inv]
    rw [conj_pow,h.eq.symm,mul_assoc,mul_inv_cancel,mul_one]
  simp only [map_mul,map_inv,mul_inv_eq_iff_eq_mul] at he
  exact he.symm

theorem conjugate_product {l : List (F × ℤ)} {x : F} (hn : (l.map Prod.snd).sum ≠ 0)
    (h : rho (foldFree (l.map fun p => p.1*x^p.2*p.1⁻¹).prod) = 1) :
    rho (foldFree x) = 1 := by
  have he := (Expression.conjugates l).injective (by rwa [Expression.weight_conjugates])
    (x := x) (y := 1) (by simpa [Expression.fill_conjugates] using h)
  simpa using he

end
end Burau4.FoldRigidity
