import Proofs.CompassGapOrderScan

/-! One decoder works across the degree comparison, the pair scan, and the signed count bound. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise
noncomputable section

def acceptsStep (b : Bool) (p : Parity.Letter) (v : Walk) :=
  Gap (Parity.side b (point p v)) ∨
    (saved b p v=some (topPair b (p::v)) → cheap b (p::v))

def acceptsWalk (b : Bool) (w : Walk) :=
  succeeds b w=true ∧ ∀ u p v, w=u++p::v → acceptsStep b p v

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}

theorem head_eq_gap (a : Gap (Parity.side b (point p v)))
    (c : Gap (Parity.side b (point q w))) (e : output (Y (p::v))=output (Y (q::w))) :
    p.2=q.2 := by
  by_contra n
  have z : changeDir p q=true := by
    cases t : p.2 <;> cases u : q.2 <;> simp [changeDir,Crest.flip,t,u,sign] at n ⊢
  have g : point p v=pivot true (disp p q) (point q w) := by
    rw [← z,point,point]; exact col_change _ _ _ _ e
  rw [g] at a
  cases b
  · exact c.conflict (k:=disp p q) a
  simp only [Parity.side,ite_true,dual_pivot] at a
  exact c.conflict (k:=-disp p q) a

theorem acceptsWalk.tail (a : acceptsWalk b (p::v)) : acceptsWalk b v :=
  ⟨succeeds_tail a.1,fun u q w e => a.2 (p::u) q w (congrArg (p :: ·) e)⟩

theorem acceptsWalk.head (a : acceptsWalk b (p::v)) (c : acceptsWalk b (q::w))
    (e : output (Y (p::v))=output (Y (q::w))) : p=q := by
  by_contra n
  have f : (cheap b (p::v) ∨ cheap b (q::w)) := by
    rcases a.2 [] p v rfl with f|f
    · rcases c.2 [] q w rfl with g|g
      · exact (n (same_sign_level (rises a.1).le (rises c.1).le (head_eq_gap f g e) e)).elim
      exact .inr (g (alternative c.1 (rises a.1) e.symm (Ne.symm n)))
    exact .inl (f (alternative a.1 (rises c.1) e n))
  rcases f with t|t
  · exact n ((t.clear a.1).head c.1 e)
  exact n ((t.clear c.1).head a.1 e.symm).symm



theorem acceptsWalk.unique (a : acceptsWalk b v) (c : acceptsWalk b w)
    (e : output (Y v)=output (Y w)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons q w => exact ((above_empty c.1).ne (same_height e _)).elim
  | cons p v ih =>
    cases w with
    | nil => exact ((above_empty a.1).ne (same_height e.symm _)).elim
    | cons q w =>
      have t := a.head c e
      subst q
      obtain ⟨i,d⟩ := p
      rw [Y_cons,Y_cons] at e
      exact congrArg ((i,d) :: ·) (ih a.tail c.tail (output_cancel _ e))

theorem use_clear (a : Excess.clear b w) : acceptsWalk b w :=
  ⟨a.1,fun u p v e => .inr (a.2 u p v e)⟩

theorem use_uniform (a : uniform b w) : acceptsWalk b w := by
  refine ⟨a.success,?_⟩
  rintro u p v rfl
  left
  induction u with
  | nil => exact ordered_gap a.ordered
  | cons q u ih => exact ih a.tail

theorem use_check (a : check b w=true) : acceptsWalk b w := by
  induction w with
  | nil => exact ⟨rfl,fun _ _ _ e => by simp at e⟩
  | cons p w ih =>
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨_,u,f⟩ := scan_sound h
    refine ⟨u,?_⟩
    rintro (_|⟨q,r⟩) i v e
    · cases e; exact .inl f
    exact (ih (check_tail a)).2 r i v (List.cons.inj e).2
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
