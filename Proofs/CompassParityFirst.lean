import Proofs.CompassParityClimb

/-! In reduced words the first loss of degree is between like signs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame

def FirstLoss (b : Bool) (w : Walk) := ∃ u, ∃ p q : Letter, ∃ v,
  w=u++p::q::v ∧ p.2=q.2 ∧ Climbs b (q::v) ∧ tie b p q v

variable {b : Bool} {v w : Walk} {p q : Letter} {s : Pair}

theorem same_direction (r : FreeGroup.IsReduced (p::q::w))
    (h : report b q w=some s) (a : (along b p q s).c.coeff=0) : p.2=q.2 := by
  have t := straight_required (report_sound h).1.ne
    (d:=changeDir p q) (k:=orient b (disp p q)) a
  by_contra u
  have e := mt (FreeGroup.isReduced_cons_cons.mp r).1 u
  obtain ⟨i,d⟩ := p
  obtain ⟨j,f⟩ := q
  cases b <;> cases d <;> cases f <;>
    simp [changeDir,Crest.flip,orient,disp,power,sign] at * <;> omega


theorem first_loss (r : FreeGroup.IsReduced w) (a : succeeds b w=false) :
    FirstLoss b w := by
  induction w with
  | nil => contradiction
  | cons p w ih =>
    cases w with
    | nil => simp [succeeds,report] at a
    | cons q w =>
      cases h : report b q w with
      | none =>
        obtain ⟨u,i,j,l,t,g⟩ :=
          ih (FreeGroup.isReduced_cons_cons.mp r).2 (by simp [succeeds,h])
        exact ⟨p::u,i,j,l,congrArg (p :: ·) t,g⟩
      | some z =>
        have e : (along b p q z).c.coeff=0 := by
          by_contra n
          simp [succeeds,report,h,n] at a
        exact ⟨[],p,q,w,rfl,same_direction r h e,climbs (by simp [succeeds,h]),tie_at h e⟩

theorem kernel_loss (r : FreeGroup.IsReduced (p::w)) (e : rho (foldFree (Y (p::w)))=1)
    (b : Bool) : FirstLoss b (p::w) := by
  rcases separation e b [] p w rfl with a|a
  · exact first_loss r a
  simp [succeeds,reverseSigns,report] at a

theorem path_loss {l m : List ℤ} (e : pathM l=pathM m) (n : l≠m) (b : Bool) :
    FirstLoss b (ascent (stairs l)) ∨ FirstLoss b (ascent (stairs m)) := by
  by_cases a : checkPath b l=true
  · exact .inr (first_loss (ascent_reduced _)
      (Bool.eq_false_iff.mpr fun c => n (checkPath_unique a c e)))
  exact .inl (first_loss (ascent_reduced _) (Bool.eq_false_iff.mpr a))
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
