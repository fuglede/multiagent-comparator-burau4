import Proofs.CompassSignalRounding

/-! Read the rigidity test directly from a word on the two positive generators. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Heights Seven

/-- Count the false letters to the right of each true letter, in reading order. -/
def profile : List Bool → List ℤ
  | [] => []
  | false::w => profile w
  | true::w => (w.count false : ℤ) :: profile w

theorem balance (i : ℤ) (w : List Bool) :
    rest i w + 2*(indices i w).sum = i + w.count false := by
  induction w generalizing i with
  | nil => simp [rest,indices]
  | cons d w ih =>
    cases d
    · simp [rest,indices,ih]; ring
    · have h := ih (-i)
      simp [rest,indices]; omega

theorem stairs_indices (i : ℤ) (w : List Bool) :
    stairs (indices i w) = (profile w).map (fun x => x - rest i w) := by
  induction w generalizing i with
  | nil => rfl
  | cons d w ih =>
    cases d
    · exact ih (i+1)
    · rw [indices,stairs,ih,profile,List.map_cons,rest]
      have h := balance (-i) w
      exact congrArg (· :: _) (show i + 2*(indices (-i) w).sum =
        (w.count false : ℤ) - rest (-i) w by omega)

def Curve.lower (t : Curve) (z : ℤ) : Curve := {t with u := t.u-z}

theorem Fits.lower {D : ℤ} {t : Curve} {l : List ℤ} (h : Fits D t l) (r : ℤ) :
    Fits D (t.lower (D*r)) (l.map (· - r)) := by
  induction l generalizing t with
  | nil => trivial
  | cons i l ih =>
    have he : (t.lower (D*r)).next = t.next.lower (D*r) := by
      simp [Curve.lower,Curve.next]; omega
    rw [Fits] at h
    rw [List.map_cons,Fits,he]
    have hb : D*(i-r)-(t.lower (D*r)).head = D*i-t.head := by
      simp only [Curve.head,Curve.lower]; ring
    exact ⟨hb.symm ▸ h.1,ih h.2⟩

theorem product_eq {v w : List Bool} (h : positive v = positive w) : product v = product w := by
  have he := swap_pos v
  rw [h,swap_pos] at he
  exact mul_right_cancel he.symm

theorem positive_rigid {v w : List Bool} {D : ℤ} {t : Curve} (hD : 0 < D)
    (hf : Fits D t (profile v)) (h : positive v = positive w) : v = w := by
  obtain ⟨he,hr⟩ := signature.mp (product_eq h)
  have hi := pathM_rigid hD (t := t.lower (D*rest 0 v))
    (by rw [stairs_indices]; exact hf.lower _) he
  have hu := recover_indices v 0
  rwa [hi,hr,recover_indices,eq_comm] at hu

def Irregular (v : List Bool) : Prop :=
  ∀ D : ℤ, 0 < D → ∀ t : Curve, ¬ Fits D t (profile v)

theorem irregular {v w : List Bool} (h : positive v = positive w) (hne : v ≠ w) :
    Irregular v ∧ Irregular (flip v) := by
  constructor
  · exact fun _ hD _ hf => hne (positive_rigid hD hf h)
  · intro _ hD _ hf
    have e := positive_rigid hD hf (flip_positive h)
    apply hne
    simpa [flip,Function.comp_def] using congrArg flip e

end
end Burau4.Compass.Signal
