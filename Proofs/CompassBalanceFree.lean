import Proofs.CompassBalanceReader

/-! From the column invariant to injectivity of the Burau representation on the pair. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open NormalizedReflectionFrame

variable {r u : Bool → ℤ} {C : Col → Prop}

theorem Reader.collect (p : Reader r u C) (w : List (Bool × Bool)) (d s : Bool)
    (h : FreeGroup.IsReduced ((d,s)::w)) :
    ∃ n : ℕ, Read r C d (((n:ℤ)+1)*expn u d s) (liftPair r u (FreeGroup.mk ((d,s)::w))) := by
  induction w generalizing d s with
  | nil =>
    refine ⟨0,?_⟩
    rw [lift_cons,show FreeGroup.mk ([] : List (Bool × Bool)) = 1 from rfl,map_one,mul_one]
    simpa using p.start_read d (expn u d s)
  | cons q w ih =>
    obtain ⟨e,b⟩ := q
    obtain ⟨t,h'⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨n,f⟩ := ih e b h'
    rw [lift_cons]
    by_cases de : d=e
    · have sb : s=b := t de
      subst e b
      refine ⟨n+1,?_⟩
      rw [show (↑(n+1:ℕ)+1 : ℤ)*expn u d s =
        expn u d s + (↑n+1)*expn u d s by push_cast; ring]
      exact f.same _
    · have de' : d = !e := by cases d <;> cases e <;> simp_all
      subst d
      have ht : u e ∣ expn u e b := by unfold expn; split <;> simp
      have hn : expn u e b≠0 := by unfold expn; split <;> simp [p.nz]
      refine ⟨0,?_⟩
      simpa using f.switch p (dvd_mul_of_dvd_right ht _) (mul_ne_zero (by omega) hn)
        (expn u (!e) s)

theorem Reader.detect (p : Reader r u C) {x : F2} (hx : x≠1) :
    ∃ d : Bool, X (framed (r d) (r d) (liftPair r u x)) 2 0 ≠ 0 := by
  have hr := FreeGroup.isReduced_toWord (x := x)
  rw [← FreeGroup.mk_toWord (x := x)]
  cases he : x.toWord with
  | nil => exact False.elim (hx (FreeGroup.toWord_eq_nil_iff.mp he))
  | cons q tail =>
    rw [he] at hr
    obtain ⟨d,s⟩ := q
    obtain ⟨n,f⟩ := p.collect tail d s hr
    have ht : u d ∣ expn u d s := by unfold expn; split <;> simp
    have hn : expn u d s≠0 := by unfold expn; split <;> simp [p.nz]
    obtain ⟨q,hq,b⟩ := f.detect p (dvd_mul_of_dvd_right ht _) (mul_ne_zero (by omega) hn)
    rcases hq with rfl|rfl
    · exact ⟨d,b⟩
    · exact ⟨!d,b⟩

theorem Reader.injective (p : Reader r u C) :
    Function.Injective ((rho.comp foldFree).comp (liftPair r u)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro w hw
  change rho (foldFree (liftPair r u w)) = 1 at hw
  change w = 1
  by_contra hn
  obtain ⟨d,e⟩ := p.detect hn
  exact e (frame_kernel hw _)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
