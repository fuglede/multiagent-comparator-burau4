import Proofs.CompassParityProfile

/-! Straight jumps must have one prescribed parity and reversals must have odd size. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame

def link (t : ℤ) (p q : ℤ × Bool) :=
  if p.2=q.2 then 2 ∣ p.1-q.1-t else ¬2 ∣ p.1-q.1

def RegularWalk (t : ℤ) (w : Walk) := w.IsChain (link t)

variable {v w : Walk} {i j t u : ℤ} {b d : Bool}

theorem link.fits (h : link t (i,d) (j,b)) :
    Fits (Crest.flip (sign b) (sign d)) (power (sign d) (i-j)) t := by
  cases b <;> cases d <;> simp [link,Fits,power,Crest.flip,sign] at * <;> omega

theorem RegularWalk.reduced (h : RegularWalk t w) : FreeGroup.IsReduced w := by
  induction w with
  | nil => simp
  | cons p w ih =>
    cases w with
    | nil => simp
    | cons q w =>
      obtain ⟨a,r⟩ := List.isChain_cons_cons.mp h
      refine FreeGroup.isReduced_cons_cons.mpr ⟨fun e => ?_,ih r⟩
      by_contra n
      simp [link,e,n] at a

theorem RegularWalk.front (h : RegularWalk t ((i,d)::w)) :
    Readable (Y ((i,d)::w)) ∧ Profile (frontCol i (sign d) (Y ((i,d)::w))) t t := by
  have mag (a : Bool) : (sign a).natAbs=1 := by cases a <;> decide
  have sig (a : Bool) : sign a=if sign a<0 then -1 else 1 := by cases a <;> decide
  induction w generalizing i d with
  | nil =>
    rw [Y_cons,show Y []=1 from map_one exchange]
    have s : Profile (frontCol i (sign d) (generator i (sign d)*1)) t t := by
      rw [mul_one,Balance.first_col,mag,run_succ,run_zero]
      exact Profile.start t t
    exact ⟨.cons .one s.paired (sig _),s⟩
  | cons q w ih =>
    obtain ⟨j,b⟩ := q
    obtain ⟨a,r⟩ := List.isChain_cons_cons.mp h
    obtain ⟨f,s⟩ := ih r
    rw [Y_cons]
    have g : Profile (frontCol i (sign d) (generator i (sign d)*Y ((j,b)::w))) t t := by
      rw [more_col i j (sign d) (sign b),mag,run_succ,run_zero]
      exact s.stable a.fits
    exact ⟨.cons f g.paired (sig _),g⟩

theorem RegularWalk.readable (h : RegularWalk t w) : Readable (Y w) := by
  cases w with
  | nil => rw [show Y []=1 from map_one exchange]; exact .one
  | cons p w => obtain ⟨_,_⟩ := p; exact h.front.1

theorem RegularWalk.unique (a : RegularWalk t v) (b : RegularWalk u w)
    (e : rho (foldFree (Y v))=rho (foldFree (Y w))) : v=w :=
  recover_walk a.reduced b.reduced a.readable b.readable (output_equal e)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
