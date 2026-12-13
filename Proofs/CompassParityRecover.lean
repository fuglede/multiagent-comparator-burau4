import Proofs.CompassParityOneEnd

/-! All signs agree in an ascent, so a common successful end suffices for uniqueness. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

variable {b : Bool} {p q : List ℤ}

theorem ClearAt.decode (a : ClearAt b p) (c : ClearAt b q) (l : p.length=q.length)
    (e : output (stairWord p)=output (stairWord q)) : stairWord p=stairWord q := by
  induction p generalizing q with
  | nil => rw [show q=[] by simpa using l.symm]
  | cons i p ih =>
    cases q with
    | nil => simp at l
    | cons j q =>
      obtain ⟨_,u⟩ := a.front
      obtain ⟨_,v⟩ := c.front
      have g := identify_level u.level v.level e
      rw [stair_cons,stair_cons,g] at e ⊢
      exact congrArg (_ * ·) (ih a.tail c.tail (by simpa using l) (output_cancel _ e))

theorem ClearAt.unique (a : ClearAt b p) (c : ClearAt b q) (e : pathM p=pathM q) : p=q :=
  (stair_eq e).2 (a.decode c (pathM_length e) (output_equal (stair_eq e).1))

def Avoid (t : ℤ) (p : List ℤ) :=
  ∀ d e, Jump p false d → Jump p true e → d+e ≠ t

theorem Avoid.clear (a : Avoid 1 p) : Clear p := by
  induction p with
  | nil => trivial
  | cons i p ih =>
    cases p with
    | nil => trivial
    | cons j p =>
      refine ⟨ih (fun d e r u => ?_),?_⟩
      · rw [add_comm]; exact a e d (.inr u) (.inr r)
      cases h : state (j::p) with
      | none => trivial
      | some r =>
        obtain ⟨d,s⟩ := r
        cases s
        · exact .inr (a _ _ (.inl ⟨rfl,rfl⟩) (.inr (state_jump h)))
        exact .inl rfl

theorem Avoid.top (a : Avoid 1 p) : ClearAt false p := by
  simpa [ClearAt,show orient false=id from rfl] using a.clear

theorem Avoid.bottom (a : Avoid (-1) p) : ClearAt true p := by
  have g : Avoid 1 (p.map Neg.neg) := by
    intro i j r u
    have := a _ _ r.neg u.neg
    omega
  exact g.clear

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
