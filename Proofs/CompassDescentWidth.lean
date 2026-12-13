import Proofs.CompassDescentTransfer

/-! Strict increase of the width is equivalent along a word to weak increase at each end. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

def size (w : Walk) := height false w + height true w

def Ascending (w : Walk) := ∀ u p v, w=u++p::v → holds p v
def Growing (w : Walk) := ∀ u p v, w=u++p::v → size v < size (p::v)

variable {v w : Walk} {p q : Parity.Letter}

theorem size_width (w : Walk) : size w = width (output (Y w)).c + 1 := by
  have t := (measured true w).shift (-1)
  change Col.Peak (T (-1)*(T 1*invert (output (Y w)).c)) _ at t
  rw [← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul] at t
  have h : high (output (Y w)).c=height false w := (measured false w).high_eq
  rw [size,width,h,t.high_eq]
  omega

theorem first_rise (p : Parity.Letter) (b : Bool) : height b [p]=height b [] + 1 := by
  have h := (report_peak (p:=p) (w:=[]) (b:=b) (s:=Parity.initial b) rfl).high_eq
  rw [height,h,height,(observed_empty _).high_eq]
  cases b <;> rfl

theorem size_step (r : FreeGroup.IsReduced (p::q::w)) (u : holds q w) :
    size (q::w)<size (p::q::w) ↔ holds p (q::w) := by
  unfold size
  constructor
  · intro l b
    by_contra! e
    have := (transfer r u e).2
    cases b <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
  intro l
  obtain ⟨b,t⟩ := escape r u
  have := l false
  have := l true
  cases b <;> omega

theorem smaller_iff (r : FreeGroup.IsReduced (p::w)) (u : Ascending w) :
    size w<size (p::w) ↔ holds p w := by
  cases w with
  | nil =>
    have t : holds p [] := by intro b; rw [first_rise]; omega
    exact iff_of_true (by rw [size,size,first_rise,first_rise]; omega) t
  | cons q w => exact size_step r (u [] q w rfl)

theorem ascending_cons : Ascending (p::w) ↔ holds p w ∧ Ascending w := by
  constructor
  · intro a
    exact ⟨a [] p w rfl,fun u q v e => a (p::u) q v (congrArg (p :: ·) e)⟩
  rintro ⟨f,g⟩ (_|⟨s,u⟩) q v e
  · cases e; exact f
  exact g u q v (List.cons.inj e).2


theorem growing_cons : Growing (p::w) ↔ size w<size (p::w) ∧ Growing w := by
  constructor
  · intro a
    exact ⟨a [] p w rfl,fun u q v e => a (p::u) q v (congrArg (p :: ·) e)⟩
  rintro ⟨f,g⟩ (_|⟨s,u⟩) q v e
  · cases e; exact f
  exact g u q v (List.cons.inj e).2

theorem reduced_step (t : FreeGroup.IsReduced w) (g : Growing w)
    (u : size w ≤ size (p::w)) : FreeGroup.IsReduced (p::w) := by
  cases w with
  | nil => simp
  | cons q w =>
    refine FreeGroup.isReduced_cons_cons.mpr ⟨fun e => ?_,t⟩
    by_contra f
    have r : p=Parity.opposite q := Prod.ext e (by
      change p.2≠q.2 at f
      cases l : p.2 <;> cases m : q.2 <;> simp [Parity.opposite,l,m] at f ⊢)
    have := (growing_cons.mp g).1
    rw [r,size,size,back_height,back_height] at u
    exact this.not_ge u

theorem ascent_iff : Ascending w ↔ Growing w := by
  suffices (Ascending w ∨ Growing w) → Ascending w ∧ Growing w ∧ FreeGroup.IsReduced w from
    ⟨fun a => (this (.inl a)).2.1,fun a => (this (.inr a)).1⟩
  induction w with
  | nil => exact fun _ => ⟨by intro _ _ _ e; simp at e,by intro _ _ _ e; simp at e,by simp⟩
  | cons p w ih =>
    rw [ascending_cons,growing_cons]
    intro a
    obtain ⟨u,g,t⟩ := ih (a.imp And.right And.right)
    have l : size w ≤ size (p::w) := by
      rcases a with ⟨m,_⟩|⟨m,_⟩
      · exact add_le_add (m false) (m true)
      exact m.le
    have r := reduced_step t g l
    have e := smaller_iff r u
    have ma := a.elim And.left (fun h => e.mp h.1)
    exact ⟨⟨ma,u⟩,⟨e.mpr ma,g⟩,r⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
