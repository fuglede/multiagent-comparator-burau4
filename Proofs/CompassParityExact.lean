import Proofs.CompassParityWidths

/-! An exact scan checks reduction as well as equality, with no supplied reduction hypothesis. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame

variable {b : Bool} {v w : Walk} {i : ℤ} {p q : List ℤ}

theorem cancelled (d : Bool) (s : Pair) :
    (along b (i,d) (i,!d) s).c.coeff=0 := by
  have f : changeDir (i,d) (i,!d)=true := by cases d <;> rfl
  have g : orient b (disp (i,d) (i,!d))=0 := by simp [orient,disp,power]
  simp [along,f,g,predict,combine,Term.shift,Pair.x]
  split <;> simp_all

theorem succeeds_reduced (a : succeeds b w=true) : FreeGroup.IsReduced w := by
  induction w with
  | nil => simp
  | cons p w ih =>
    cases w with
    | nil => simp
    | cons q w =>
      obtain ⟨i,d⟩ := p
      obtain ⟨j,f⟩ := q
      refine FreeGroup.isReduced_cons_cons.mpr ⟨fun e => ?_,ih (succeeds_tail a)⟩
      change i=j at e
      subst j
      obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp a
      obtain ⟨r,_,n,_⟩ := report_prev t
      change d=f
      by_contra g
      have u : f=(!d) := by cases d <;> cases f <;> simp_all
      subst f
      exact n (cancelled d r)

theorem exact_unique (a : complete v=true) (c : complete w=true)
    (e : rho (foldFree (Y v))=rho (foldFree (Y w))) : v=w :=
  complete_unique a c (succeeds_reduced (Bool.and_eq_true_iff.mp a).1)
    (succeeds_reduced (Bool.and_eq_true_iff.mp c).1) e

def checkPath (b : Bool) (p : List ℤ) := succeeds b (ascent (stairs p))

theorem checkPath_unique (a : checkPath b p=true) (c : checkPath b q=true)
    (e : pathM p=pathM q) : p=q := by
  have u : (ascent (stairs p)).map Prod.snd=(ascent (stairs q)).map Prod.snd := by
    have h (r : List ℤ) : (ascent (stairs r)).map Prod.snd=List.replicate r.length true := by
      induction r with
      | nil => rfl
      | cons i l ih =>
        rw [stairs,List.length_cons,List.replicate_succ,← ih]; rfl
    rw [h,h,pathM_length e]
  have g := signs_unique a c u (output_equal (stair_eq e).1)
  exact (stair_eq e).2 (congrArg Y g)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
