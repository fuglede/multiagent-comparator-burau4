import Proofs.CompassParityCancellation

/-! The integer scan is equivalent to strict degree increase at every suffix. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

def Climbs (b : Bool) (w : Walk) := ∀ u p v, w=u++p::v →
  (observed b v).degree < (observed b (p::v)).degree

def ContainsTie (b : Bool) (w : Walk) :=
  ∃ u p q v, w=u++p::q::v ∧ tie b p q v

variable {b : Bool} {v w : Walk} {p q : Letter}

theorem stopped (e : succeeds b w=false) : ContainsTie b w := by
  induction w with
  | nil => contradiction
  | cons p w ih =>
    cases w with
    | nil => simp [succeeds,report] at e
    | cons q w =>
      cases h : report b q w with
      | none =>
        obtain ⟨u,i,j,l,t,g⟩ := ih (by simp [succeeds,h])
        exact ⟨p::u,i,j,l,congrArg (p :: ·) t,g⟩
      | some r =>
        have a : (along b p q r).c.coeff=0 := by
          by_contra n
          simp [succeeds,report,h,n] at e
        exact ⟨[],p,q,w,rfl,tie_at h a⟩

theorem suffix_success (u : Walk) (a : succeeds b (u++v)=true) : succeeds b v=true := by
  induction u with
  | nil => exact a
  | cons p u ih => exact ih (succeeds_tail a)

theorem climbs (a : succeeds b w=true) : Climbs b w := by
  rintro u p v rfl
  obtain ⟨i,j,h,g,t⟩ := rise (suffix_success u a)
  unfold Col.Peak at h g
  rw [h,g]; exact WithBot.coe_lt_coe.mpr t

theorem Climbs.excludes (a : Climbs b w) : ¬ContainsTie b w := by
  rintro ⟨u,p,q,v,e,t⟩
  exact (a _ _ _ e).not_ge t.decrease

theorem succeeds_iff : succeeds b w=true ↔ Climbs b w := by
  refine ⟨climbs,fun a => ?_⟩
  exact Bool.eq_true_of_not_eq_false fun h => a.excludes (stopped h)

theorem fails_iff : succeeds b w=false ↔ ContainsTie b w := by
  refine ⟨stopped,fun a => ?_⟩
  exact Bool.eq_false_iff.mpr fun h => (climbs h).excludes a

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
