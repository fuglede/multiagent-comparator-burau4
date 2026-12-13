import Proofs.CompassPivotTail

/-! Choose a shortest simultaneous exchange of imbalance three. It resists both pivot moves and end cancellation. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


structure Least (w : List Bool) : Prop where
  fixed : near w
  swap : exchange w
  shortest : ∀ v, near v → exchange v → w.length ≤ v.length

theorem least_of_failure (hf : ¬ Faithful) : ∃ w, Least w := by
  obtain ⟨w,hn,he⟩ := near_exchange hf
  have ht : ∃ n, ∃ l : List Bool, near l ∧ exchange l ∧ l.length = n := ⟨_,w,hn,he,rfl⟩
  classical
  obtain ⟨l,hl,hr,hk⟩ := Nat.find_spec ht
  exact ⟨l,hl,hr,fun v hv h => hk.le.trans (Nat.find_min' ht ⟨_,hv,h,rfl⟩)⟩

theorem slide_axis {l : List Bool} {a : Bool} (h : exchange (a :: (l ++ [!a]))) :
    exchange l := by
  obtain ⟨k,hk⟩ := exchange_iff_seam.mp h
  have he : step X a * ((X : ℤ[X]) • pencil l) * step X (!a) =
      step X a * Match.lift k seam * step X (!a) := by
    rw [pencil_cons,pencil_append,pencil_cons,show pencil [] = 1 from rfl,mul_one,← mul_assoc] at hk
    rw [mul_smul_comm,smul_mul_assoc,hk,Match.left_lift,Match.right_lift,seam_step,Match.lift,
      Match.lift,smul_comm]
  have hl : step X a * ((X : ℤ[X]) • pencil l) = step X a * Match.lift k seam := by
    have hh := congrArg (fun Z => Z * (step X (!a)).adjugate) he
    simp only [mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_one] at hh
    have hd : (step (X : ℤ[X]) (!a)).det ≠ 0 := by simpa [pencil] using det_ne [!a]
    rw [mul_smul_comm]
    exact smul_right_injective PM hd hh
  have hv : (X : ℤ[X]) • pencil l = Match.lift k seam :=
    (OpenSlot.cancel_prefix [a]).mp (by simpa [pencil] using hl)
  intro d
  apply smul_right_injective PM (X_ne_zero (R := ℤ))
  dsimp only
  rw [← mul_smul_comm,← smul_mul_assoc,hv,Match.left_lift,Match.right_lift,seam_axis]

theorem Least.ends {l : List Bool} {a b : Bool} (h : Least (a::(l++[b]))) : a = b := by
  by_contra hn
  have hb : b = !a := by revert hn; cases a <;> cases b <;> decide
  subst b
  have hh : near l := by
    have := h.fixed
    cases a <;> simp [near] at this ⊢ <;> omega
  have := h.shortest l hh (slide_axis h.swap)
  simp at this



variable {w : List Bool}

theorem near.move_fixed (h : near w) (a : Bool) : near (move a w) := by
  obtain ⟨he,hc⟩ := cycle_parse h.data.1 a
  have ht := hc.shift.1
  rw [he] at ht
  have := counts w
  have := counts (move a w)
  change (move a w).length + 2*w.count false = w.length + 2*(move a w).count false at ht
  unfold near at *
  omega

theorem near.move_exchange (h : near w) (he : exchange w) (a : Bool) : exchange (move a w) := by
  have hh := changed a (legs a w)
  rw [(cycle_parse h.data.1 a).1] at hh
  exact fun d => (hh.sends_iff _ _).mp (he d)

theorem Least.both (h : Least w) (a : Bool) :
    (legs a w).count .long ≤ (legs a w).count .short := by
  have he := length_change a (legs a w)
  rw [(cycle_parse h.fixed.data.1 a).1] at he
  have hh := h.shortest _ (h.fixed.move_fixed a) (h.fixed.move_exchange h.swap a)
  unfold move at hh
  omega

theorem Least.shape (h : Least w) : ∃ a s, w = a::(s++[a]) := by
  have := h.fixed.data.2.2.1
  cases w with
  | nil => simp at this
  | cons a r =>
    induction r using List.reverseRecOn with
    | nil => simp at this
    | append_singleton s b _ => exact ⟨a,s,by rw [h.ends]⟩
end
end Burau4.Compass.Pivot
