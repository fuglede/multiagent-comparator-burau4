import Proofs.CompassCrestFrame

/-! Collect a freely reduced word into nonzero signed powers without enumerating syllables. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

def liftPair (r u : Bool → ℤ) : F2 →* F2 :=
  FreeGroup.lift fun d => generator (r d) (u d)

def expn (u : Bool → ℤ) (d s : Bool) := if s then u d else -u d

variable {m : ℤ} {r u : Bool → ℤ}

structure PairData (m : ℤ) (r u : Bool → ℤ) : Prop where
  large : 3 ≤ m
  space : 2 ≤ |r true - r false|
  dv : ∀ d, m ∣ u d
  nz : ∀ d, u d ≠ 0

theorem PairData.space' (a : PairData m r u) (d : Bool) :
    2 ≤ |r d - r (!d)| := by
  cases d
  · rw [abs_sub_comm]; exact a.space
  exact a.space

theorem PairData.power (a : PairData m r u) (d s : Bool) (n : ℕ) :
    m ∣ ((n:ℤ)+1)*expn u d s ∧ ((n:ℤ)+1)*expn u d s ≠ 0 := by
  constructor
  · apply dvd_mul_of_dvd_right
    unfold expn; split <;> simp [a.dv]
  · apply mul_ne_zero (by omega)
    unfold expn; split <;> simp [a.nz]

theorem lift_cons (r u : Bool → ℤ) (d s : Bool) (w : List (Bool × Bool)) :
    liftPair r u (FreeGroup.mk ((d,s)::w)) =
      generator (r d) (expn u d s) * liftPair r u (FreeGroup.mk w) := by
  cases s <;> simp [liftPair,FreeGroup.lift_mk,expn,gen_inv]

theorem PairData.head (a : PairData m r u) (w : List (Bool × Bool)) (d s : Bool)
    (h : FreeGroup.IsReduced ((d,s)::w)) :
    ∃ n : ℕ, AtHead m (r d) (r (!d)) (((n:ℤ)+1) * expn u d s)
      (liftPair r u (FreeGroup.mk ((d,s)::w))) := by
  induction w generalizing d s with
  | nil =>
    refine ⟨0,?_⟩
    rw [lift_cons,show FreeGroup.mk ([] : List (Bool × Bool)) = 1 from rfl,map_one,mul_one]
    simpa using AtHead.start m (expn u d s) (a.space' d)
  | cons p w ih =>
    obtain ⟨e,b⟩ := p
    obtain ⟨t,h'⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨n,f⟩ := ih e b h'
    rw [lift_cons]
    by_cases de : d=e
    · have sb : s=b := t de
      subst e b
      refine ⟨n+1,?_⟩
      rw [show (↑(n+1:ℕ)+1 : ℤ) * expn u d s =
        expn u d s + (↑n+1)*expn u d s by push_cast; ring]
      exact f.same _
    · have de' : d = !e := by cases d <;> cases e <;> simp_all
      subst d
      obtain ⟨ht,hn⟩ := a.power e b n
      refine ⟨0,?_⟩
      have es := a.space' (!e)
      rw [Bool.not_not] at es
      simpa using f.switch a.large ht hn es (expn u (!e) s)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
