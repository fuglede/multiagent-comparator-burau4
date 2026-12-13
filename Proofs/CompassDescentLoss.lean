import Proofs.CompassDescentExamples

/-! The first strict loss at a specified end needs matching of two terms, even after ties. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

open NormalizedReflectionFrame

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}

def lost (b : Bool) (w : Walk) := ∃ (u : Walk) (p q : Parity.Letter) (v : Walk),
  w=u++p::q::v ∧ p.2=q.2 ∧ Weak b (q::v) ∧
  Col.Cap ((incoming b p q v).y+observed b (q::v)) (height b (q::v)-2)

theorem first_drop (red : FreeGroup.IsReduced w) (a : ¬Weak b w) : lost b w := by
  induction w with
  | nil => exact (a (by intro u p v e; simp at e)).elim
  | cons p w ih =>
    have d : FreeGroup.IsReduced w := by
      cases w with
      | nil => simp
      | cons q w => exact (FreeGroup.isReduced_cons_cons.mp red).2
    by_cases h : Weak b w
    · have l : height b (p::w)<height b w := by
        by_contra! e
        apply a
        rintro (_|⟨r,u⟩) i v t
        · cases t; exact e
        exact h u i v (List.cons.inj t).2
      cases w with
      | nil => rw [first_rise] at l; omega
      | cons q w =>
        refine ⟨[],p,q,w,rfl,?_,h,drop_iff.mp l⟩
        by_contra n
        exact l.not_ge (switch_rise red n (h [] q w rfl)).le
    obtain ⟨u,i,j,v,e,f⟩ := ih d h
    exact ⟨p::u,i,j,v,congrArg (p :: ·) e,f⟩

theorem path_unique {l m : List ℤ} (a : Weak b (ascent (stairs l)))
    (d : Weak b (ascent (stairs m))) (e : pathM l=pathM m) : l=m := by
  have t (r : List ℤ) : (ascent (stairs r)).map Prod.snd=List.replicate r.length true := by
    induction r with
    | nil => rfl
    | cons i l ih =>
      rw [stairs,List.length_cons,List.replicate_succ,← ih]; rfl
  have g := a.decode d (by rw [t,t,pathM_length e]) (output_equal (stair_eq e).1)
  exact (stair_eq e).2 (congrArg Y g)

theorem path_drop {l m : List ℤ} (e : pathM l=pathM m) (n : l≠m) (b : Bool) :
    lost b (ascent (stairs l)) ∨ lost b (ascent (stairs m)) := by
  by_cases a : Weak b (ascent (stairs l))
  · exact .inr (first_drop (ascent_reduced _) fun d => n (path_unique a d e))
  exact .inl (first_drop (ascent_reduced _) a)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
