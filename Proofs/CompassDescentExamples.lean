import Proofs.CompassDescentRecover

/-! Both recovery modes admit strict degree losses, including arbitrarily deep matching of input terms. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b strict : Bool} {p q : Parity.Letter} {w : Walk} {n : ℕ}

theorem Recover.cons (a : Recover b strict w) (r : FreeGroup.IsReduced (p::w))
    (l : Permit b strict p w) : Recover b strict (p::w) := by
  refine ⟨r,?_⟩
  rintro (_|⟨q,u⟩) i v e
  · cases e; exact l
  exact a.2 u i v (List.cons.inj e).2

theorem power_rise (b : Bool) (q : Parity.Letter) (n : ℕ) :
    height b (powerTail q n)<height b (q::powerTail q n) := by
  rw [← power_succ,power_height,power_height]; omega

theorem power_recover (b strict : Bool) (q : Parity.Letter) (n : ℕ) :
    Recover b strict (powerTail q n) := by
  induction n with
  | zero => exact ⟨by simp [powerTail],fun _ _ _ e => by simp [powerTail] at e⟩
  | succ n ih =>
    have r := (ascent_iff.mpr (power_grows q (n+1))).reduced
    rw [power_succ] at r ⊢
    exact ih.cons r (.inl ⟨power_holds q n,fun _ => power_rise _ _ _⟩)

theorem beyond_growth (s : p.2=q.2) (t : Parity.orient b (disp p q)=1) (h : 2≤n)
    (j : strict=false → n=2) :
    Recover b strict (p::q::powerTail q n) ∧ ¬Growing (p::q::powerTail q n) := by
  have a := (power_fall s).mpr ⟨t,h⟩
  have u := power_recover b strict q (n+1)
  rw [power_succ] at u
  refine ⟨u.cons (FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => s,u.1⟩)
    (.inr ⟨q,_,rfl,power_holds q n,a,fun f => (power_rise _ _ _).ne f.flat,?_⟩),?_⟩
  · intro l f
    have := (power_match s (show (0:ℤ)<3 by decide)).mp f
    have := j l; omega
  intro g
  exact a.not_ge (ascent_iff.mpr g [] p _ rfl b)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
