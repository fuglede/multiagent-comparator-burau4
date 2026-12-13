import Proofs.CompassBalanceLevels

/-! Collect powers in the two-level family while preserving the adjacent sum condition. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

variable {m i k l : ℤ} {x : F2}

theorem Traverses.add_power (h : Traverses m i k x) (t : |k| ≤ |l+k|) (n : l+k≠0) :
    Traverses m i (l+k) (generator i l*x) := by
  have e : generator i l*generator i k=generator i (l+k) := by
    simp only [generator,zpow_add,zpow_neg]
    group
  cases h with
  | start i _ => rw [e]; exact .start _ n
  | more a b c d => rw [← mul_assoc,e]; exact a.more b n (by omega)

variable {r u : Bool → ℤ}

structure Distant (m : ℤ) (r u : Bool → ℤ) : Prop where
  large : 3≤m
  gap : |r true-r false|=m
  nz (d : Bool) : u d≠0
  total : 4 ≤ |u true|+|u false|

theorem magnitude (u : Bool → ℤ) (d s : Bool) (n : ℕ) :
    |((n:ℤ)+1)*expn u d s| = (n:ℤ)*|u d|+|u d| := by
  rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ (n:ℤ)+1),expn]
  split <;> simp [add_mul]

theorem Distant.collect (p : Distant m r u) (w : List (Bool × Bool)) (d s : Bool)
    (h : FreeGroup.IsReduced ((d,s)::w)) :
    ∃ n : ℕ, Traverses m (r d) (((n:ℤ)+1)*expn u d s)
      (liftPair r u (FreeGroup.mk ((d,s)::w))) := by
  have he (d s : Bool) : expn u d s≠0 := by unfold expn; split <;> simp [p.nz]
  induction w generalizing d s with
  | nil =>
    refine ⟨0,?_⟩
    rw [lift_cons,show FreeGroup.mk ([] : List (Bool × Bool)) = 1 from rfl,map_one,mul_one]
    simpa using Traverses.start (m:=m) (r d) (he d s)
  | cons q w ih =>
    obtain ⟨e,b⟩ := q
    obtain ⟨t,h'⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨n,f⟩ := ih e b h'
    rw [lift_cons]
    by_cases de : d=e
    · have sb : s=b := t de
      subst e b
      refine ⟨n+1,?_⟩
      have z : (↑(n+1:ℕ)+1 : ℤ)*expn u d s =
        expn u d s + (↑n+1)*expn u d s := by push_cast; ring
      rw [z]
      apply f.add_power
      · rw [← z,magnitude,magnitude,Nat.cast_succ,add_mul,one_mul]
        have := abs_nonneg (u d)
        omega
      rw [← z]
      exact mul_ne_zero (by omega) (he d s)
    · have de' : d = !e := by cases d <;> cases e <;> simp_all
      subst d
      refine ⟨0,?_⟩
      rw [Nat.cast_zero,zero_add,one_mul]
      refine f.more ?_ (he _ _) ?_
      · cases e
        · exact p.gap
        rw [abs_sub_comm]; exact p.gap
      have u₁ : |expn u (!e) s| = |u (!e)| := by unfold expn; split <;> simp
      rw [magnitude,u₁]
      have u₂ : 0 ≤ (n:ℤ)*|u e| := mul_nonneg (by omega) (abs_nonneg _)
      have u₃ := p.total
      cases e <;> simp only [Bool.not_true,Bool.not_false] <;> omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
