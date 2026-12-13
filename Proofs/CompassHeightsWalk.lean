import Proofs.CompassPivotCertificate

/-! Lift the six-direction walk to integral heights. The bounds include both endpoints. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

def rise (w : List Bool) : ℤ := w.count true - (w.count false : ℤ)

def Band (n k : ℤ) (w : List Bool) : Prop :=
  ∀ l r, w = l ++ r → 0 ≤ k + rise l ∧ k + rise l ≤ n

variable {w v : List Bool} {n k : ℤ}

@[simp] theorem rise_nil : rise [] = 0 := by simp [rise]

@[simp] theorem rise_P : rise (true::w) = 1 + rise w := by
  simp [rise]
  omega

@[simp] theorem rise_Q : rise (false::w) = -1 + rise w := by
  simp [rise]
  omega

theorem rise_append (w v : List Bool) : rise (w++v) = rise w + rise v := by
  simp [rise]
  omega

theorem rise_flip (w : List Bool) : rise (flip w) = -rise w := by
  rw [rise,(flip_counts w).1,(flip_counts w).2,rise]
  omega

theorem level (h : IdentityCycle w) : rise w = 0 := by simp [rise,h.equal]

theorem Band.start (h : Band n k w) : 0 ≤ k ∧ k ≤ n := by
  simpa using h [] w rfl

theorem Band.finish (h : Band n k w) : 0 ≤ k + rise w ∧ k + rise w ≤ n :=
  h w [] (List.append_nil _).symm

@[simp] theorem band_nil : Band n k [] ↔ 0 ≤ k ∧ k ≤ n :=
  ⟨Band.start, fun h l r e => by simp at e; simpa [e.1] using h⟩

theorem band_cons (d : Bool) :
    Band n k (d::w) ↔ (0 ≤ k ∧ k ≤ n) ∧ Band n (k + rise [d]) w := by
  refine ⟨fun h => ⟨h.start, fun l r e => ?_⟩,fun h l r e => ?_⟩
  · rw [add_assoc,← rise_append]
    exact h _ _ (congrArg (d :: ·) e)
  · cases l with
    | nil => simpa using h.1
    | cons b l =>
      obtain ⟨rfl,he⟩ := List.cons.inj e
      have hh := h.2 l r he
      rw [add_assoc,← rise_append] at hh
      exact hh

theorem band_append :
    Band n k (w++v) ↔ Band n k w ∧ Band n (k+rise w) v := by
  induction w generalizing k with
  | nil => simp only [List.nil_append,rise_nil,add_zero,band_nil]; exact ⟨fun h => ⟨h.start,h⟩,And.right⟩
  | cons d w ih =>
    rw [List.cons_append,band_cons,band_cons,ih,← and_assoc,add_assoc,
      ← rise_append]
    rfl

theorem Band.rotate (h : Band n k (w++v)) (hz : rise (w++v) = 0) :
    Band n (k+rise w) (v++w) := by
  rw [rise_append] at hz
  rw [band_append,add_assoc,hz,add_zero]
  exact (band_append.mp h).symm

theorem Band.flipDir (h : Band n k w) : Band n (n-k) (flip w) := by
  induction w generalizing k with
  | nil => rw [show flip [] = [] from rfl,band_nil]; have := h.start; omega
  | cons d w ih =>
    rw [band_cons] at h
    change Band n (n-k) ((!d)::flip w)
    rw [band_cons,show [!d] = flip [d] from rfl,rise_flip,show
        n-k + -rise [d] = n-(k+rise [d]) by omega]
    exact ⟨by omega, ih h.2⟩

end
end Burau4.Compass.Heights
