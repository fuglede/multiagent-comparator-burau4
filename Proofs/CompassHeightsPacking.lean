import Proofs.CompassHeightsTight

/-! Return to a central level either in a pair of opposite steps or with three equal steps. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

inductive Piece where
  | loop (d : Bool)
  | cross (d : Bool)
  deriving DecidableEq, Repr

def emit : Piece → List Bool
  | .loop d => [d,!d]
  | .cross d => [d,d,d]

def expand (s : List Piece) := s.flatMap emit

variable {n : ℕ} {k : ℤ} {w v : List Bool}

theorem centered (b : Piece) (hk : k % 3 = 1) : (k + rise (emit b)) % 3 = 1 := by
  cases b with
  | loop d | cross d => cases d <;> simp [emit] <;> omega

theorem Tight.next (h : Tight n k ((d::d::e::w)++v)) (hk : k % 3 = 1) : d = e := by
  have ht := Tight.turn (w := [d]) (v := d::e::(w++v)) h
  exact ht.straight (by cases d <;> simp [charge] <;> omega)

theorem Tight.pack (h : Tight n k (w++v)) (hk : k % 3 = 1) (he : (k+rise w)%3 = 1) :
    ∃ s, expand s = w := by
  induction w using WellFounded.induction (measure (fun w : List Bool => w.length)).wf generalizing k v with
  | h w ih =>
    cases w with
    | nil => exact ⟨[],rfl⟩
    | cons d w =>
      have step {b : Piece} {r : List Bool} (hr : d::w = emit b ++ r)
          (hs : r.length < (d::w).length) : ∃ s, expand s = d::w := by
        rw [hr,List.append_assoc] at h
        rw [hr,rise_append,← add_assoc] at he
        have ht := h.turn
        rw [List.append_assoc] at ht
        obtain ⟨s,h'⟩ := ih r hs ht (centered b hk) he
        exact ⟨b::s,by rw [hr,← h']; rfl⟩
      cases w with
      | nil => cases d <;> simp at he <;> omega
      | cons e r =>
        by_cases heq : d = e
        · subst e
          cases r with
          | nil => cases d <;> simp at he <;> omega
          | cons f r =>
            obtain rfl := h.next hk
            exact step (b := .cross d) (r := r) rfl (by simp; omega)
        · have : e = !d := by cases d <;> cases e <;> first | rfl | contradiction
          subst e
          exact step (b := .loop d) (r := r) rfl (by simp)

theorem failure_packed (hf : ¬ Faithful) : ∃ n s, Tight n 1 (expand s) := by
  obtain ⟨n,k,w,h⟩ := has_tight hf
  obtain ⟨l,r,rfl,hl⟩ := h.least.bottom h.toIdentityCycle h.band
  have h0 := h.turn
  rw [hl] at h0
  obtain ⟨u,hu⟩ := first_up h0.toIdentityCycle h0.band
  rw [hu] at h0
  have h1 := Tight.turn (w := [true]) (v := u) h0
  simp at h1
  obtain ⟨s,hs⟩ := Tight.pack (w := u++[true]) (v := []) (by simpa using h1 : Tight n 1 _)
    (by decide) (by rw [level h1.toIdentityCycle]; decide)
  exact ⟨n,s,hs.symm ▸ h1⟩

end
end Burau4.Compass.Heights
