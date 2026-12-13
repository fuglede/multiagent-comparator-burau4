import Proofs.CompassBalanceLattice

/-! Collect powers in an arbitrarily indexed family with at most one short generator. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

variable {α : Type} {r u : α → ℤ}

structure Family (r u : α → ℤ) : Prop where
  levels : Function.Injective r
  spaced (i j : α) : 3 ∣ r i-r j
  nz (i : α) : u i≠0
  large (i j : α) : i≠j → 3≤|u i| ∨ 3≤|u j|

def familyMap (r u : α → ℤ) : FreeGroup α →* F2 :=
  FreeGroup.lift fun d => generator (r d) (u d)

def signedPower (u : α → ℤ) (d : α) (s : Bool) := if s then u d else -u d

theorem family_cons (r u : α → ℤ) (d : α) (s : Bool) (w : List (α × Bool)) :
    familyMap r u (FreeGroup.mk ((d,s)::w)) =
      generator (r d) (signedPower u d s) * familyMap r u (FreeGroup.mk w) := by
  cases s <;> simp [familyMap,FreeGroup.lift_mk,signedPower,gen_inv]

theorem mag (u : α → ℤ) (d : α) (s : Bool) (n : ℕ) :
    |((n:ℤ)+1)*signedPower u d s| = (n:ℤ)*|u d|+|u d| := by
  rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ (n:ℤ)+1),signedPower]
  split <;> simp [add_mul]

theorem Family.collect (p : Family r u) (w : List (α × Bool)) (d : α) (s : Bool)
    (h : FreeGroup.IsReduced ((d,s)::w)) :
    ∃ n : ℕ, Lattice (r d) (((n:ℤ)+1)*signedPower u d s)
      (familyMap r u (FreeGroup.mk ((d,s)::w))) := by
  have he (d : α) (s : Bool) : signedPower u d s≠0 := by
    unfold signedPower; split <;> simp [p.nz]
  induction w generalizing d s with
  | nil =>
    refine ⟨0,?_⟩
    rw [family_cons,show FreeGroup.mk ([] : List (α × Bool)) = 1 from rfl,map_one,mul_one]
    simpa using Lattice.start (r d) (he d s)
  | cons q w ih =>
    obtain ⟨e,b⟩ := q
    obtain ⟨t,h'⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨n,f⟩ := ih e b h'
    rw [family_cons]
    by_cases de : d=e
    · have sb : s=b := t de
      subst e b
      refine ⟨n+1,?_⟩
      have z : (↑(n+1:ℕ)+1 : ℤ)*signedPower u d s =
        signedPower u d s + (↑n+1)*signedPower u d s := by push_cast; ring
      rw [z]
      apply f.add_power
      · rw [← z,mag,mag,Nat.cast_succ,add_mul,one_mul]
        have := abs_nonneg (u d)
        omega
      rw [← z]
      exact mul_ne_zero (by omega) (he d s)
    refine ⟨0,?_⟩
    rw [Nat.cast_zero,zero_add,one_mul]
    refine f.more (p.spaced _ _) (p.levels.ne de) (he _ _) ?_
    have a : |signedPower u d s| = |u d| := by unfold signedPower; split <;> simp
    rw [mag,a]
    have b : 0 ≤ (n:ℤ)*|u e| := mul_nonneg (by omega) (abs_nonneg _)
    have := p.large d e de
    omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
