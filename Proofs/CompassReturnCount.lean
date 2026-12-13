import Proofs.CompassReturnRoute

/-! Closed formulas for the lost depth and the second coefficient. A block starts at a first repeated sign. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

def cost : List Bool → ℤ
  | [] => 0
  | false::v => 2+cost v
  | true::v => 3+cost v

def blocks (i : Bool) : List Bool → ℤ
  | [] => 0
  | false::v => (if i then 1 else 0)+blocks false v
  | true::v => blocks true v

def twist : List Bool → ℤ → ℤ
  | [], t => t
  | false::v, t => twist v t
  | true::v, t => twist v (-t)

def edge (a m d n : ℤ) (s : Bool) :=
  (d=2 ∧ (m+n=a ∨ (s=true ∧ m+n=0) ∨ (s=false ∧ m+n=2*a))) ∨
  (d=3 ∧ s=true ∧ (m+n=a ∨ m+n=2*a))

variable {d a m t n f : ℤ} {l : List Bool} {s i : Bool}

theorem twist_add (l : List Bool) (x y : ℤ) :
    twist l (x+y)=twist l x+twist l y := by
  induction l generalizing x y with
  | nil => rfl
  | cons b l ih =>
    cases b
    · exact ih _ _
    simp only [twist,neg_add,ih]

theorem Route.count (g : Route a m d t n f l s) (h : f=if i then 0 else -t) :
    twist l t= -a ∧ edge a m (d-cost l) (twist l n+blocks i l*twist l t) s := by
  induction g generalizing i with
  | two l =>
    simp only [twist,cost,blocks,zero_mul,add_zero,sub_zero]
    exact ⟨True.intro,.inl ⟨rfl,l⟩⟩
  | three l =>
    simp only [twist,cost,blocks,zero_mul,add_zero,sub_zero]
    exact ⟨True.intro,.inr ⟨rfl,rfl,l⟩⟩
  | @same d t n f v s g ih =>
    obtain ⟨e,u⟩ := ih (i:=false) rfl
    simp only [cost,blocks,twist,show d-(2+cost v)=d-2-cost v by omega]
    refine ⟨e,?_⟩
    subst f
    cases i
    · simpa only [Bool.false_eq_true,↓reduceIte,add_neg_cancel_right,zero_add] using u
    simp only [↓reduceIte,add_zero,twist_add] at u ⊢
    convert u using 1
    ring
  | @turn d t n f v s g ih =>
    simp only [twist,cost,blocks,show d-(3+cost v)=d-3-cost v by omega]
    exact ih (i:=true) rfl

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
