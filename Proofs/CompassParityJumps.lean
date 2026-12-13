import Proofs.CompassParityAscent

/-! A stopped scan certifies two jumps an odd number of positions apart whose sum is a unit. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

def Jump : List ℤ → Bool → ℤ → Prop
  | [],_,_ | [_],_,_ => False
  | i::j::p,s,d => (s=false ∧ d=j-i) ∨ Jump (j::p) (!s) d

def Apart (p : List ℤ) := ∀ d e, Jump p false d → Jump p true e → |d+e| ≠ 1

variable {i j d : ℤ} {s : Bool} {p q : List ℤ}

theorem state_jump (a : state p=some (d,s)) : Jump p s d := by
  induction p generalizing d s with
  | nil => simp [state] at a
  | cons i p ih =>
    cases p with
    | nil => simp [state] at a
    | cons j p =>
      rw [state] at a
      rw [Jump]
      cases h : state (j::p) with
      | none => simp [h,next] at a; exact .inl ⟨a.2,a.1.symm⟩
      | some r =>
        obtain ⟨e,b⟩ := r
        have g := ih h
        rw [h] at a
        cases b <;> rw [next] at a <;> split at a <;> cases a
        all_goals first | exact .inr g | exact .inl ⟨rfl,rfl⟩

theorem Jump.neg (a : Jump (p.map Neg.neg) s d) : Jump p s (-d) := by
  induction p generalizing s with
  | nil => exact a
  | cons i p ih =>
    cases p with
    | nil => exact a
    | cons j p =>
      rw [List.map_cons,List.map_cons,Jump] at a
      rw [Jump]
      rcases a with ⟨r,u⟩|u
      · exact .inl ⟨r,by omega⟩
      exact .inr (ih u)

theorem Apart.neg (a : Apart p) : Apart (p.map Neg.neg) := by
  intro d e r u
  have g := a _ _ r.neg u.neg
  rw [← neg_add,abs_neg] at g
  exact g


theorem Apart.tail (a : Apart (i::j::p)) : Apart (j::p) := by
  intro d e r u
  rw [add_comm]
  exact a e d (.inr u) (.inr r)

theorem Apart.clear (a : Apart p) : Clear p := by
  induction p with
  | nil => trivial
  | cons i p ih =>
    cases p with
    | nil => trivial
    | cons j p =>
      refine ⟨ih a.tail,?_⟩
      cases h : state (j::p) with
      | none => trivial
      | some r =>
        obtain ⟨d,s⟩ := r
        cases s
        · have g := a (j-i) d (.inl ⟨rfl,rfl⟩) (.inr (state_jump h))
          exact .inr (fun e => g (by rw [e,abs_one]))
        exact .inl rfl

theorem Apart.unblocked (a : Apart p) : Unblocked p := ⟨a.clear,a.neg.clear⟩

theorem Apart.unique (a : Apart p) (b : Apart q) (e : pathM p=pathM q) : p=q :=
  a.unblocked.unique b.unblocked e

theorem collision (e : pathM p=pathM q) (n : p ≠ q) :
    ∃ r ∈ [p,q], ∃ d f, Jump r false d ∧ Jump r true f ∧ |d+f|=1 := by
  by_contra! h
  exact n (Apart.unique (fun _ _ => h p (by simp) _ _) (fun _ _ => h q (by simp) _ _) e)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
