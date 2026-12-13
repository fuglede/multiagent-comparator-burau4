import Proofs.CompassBandFraction

/-! Rigidity when the labels in either direction round from a curve divided by an affine function. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

def Tracks (d : Bool) : Scale → Walk → Prop
  | _, [] => True
  | u, (i,true)::l => 0 < u.den ∧
      (d = true → i+2*(count l).a = u.round) ∧ Tracks d u.next l
  | u, (i,false)::l => 0 < u.prev.den ∧
      (d = false → -i+2*(count l).a = u.prev.round) ∧ Tracks d u.prev l

theorem Tracks.both {u : Scale} {w : Walk} {d : Bool} (h : Tracks d u w) :
    (if d then excessCost u w ≤ 0 else 0 ≤ excessCost u w) ∧
    (excessCost u w = 0 → Tracks (!d) u w) := by
  induction w generalizing u with
  | nil => simp [Tracks,excessCost_zero (w := []) rfl]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · rw [Tracks] at h
      obtain ⟨a,b,c⟩ := h
      obtain ⟨ha,hb⟩ := ih c
      rw [extra_down,Tracks]
      obtain ⟨he,hf⟩ := u.prev.minimum a (-i+2*(count w).a)
      cases d
      · rw [b rfl,Scale.extra_eq,sub_zero]
        exact ⟨ha,fun g => ⟨a,by simp,hb g⟩⟩
      · simp only [ite_true] at ha ⊢
        exact ⟨by omega,fun g => ⟨a,fun _ => hf (by omega),hb (by omega)⟩⟩
    · rw [Tracks] at h
      obtain ⟨a,b,c⟩ := h
      obtain ⟨ha,hb⟩ := ih c
      rw [extra_up,Tracks]
      obtain ⟨he,hf⟩ := u.minimum a (i+2*(count w).a)
      cases d
      · simp only [ite_false,Bool.false_eq_true] at ha ⊢
        exact ⟨by omega,fun g => ⟨a,fun _ => hf (by omega),hb (by omega)⟩⟩
      · rw [b rfl,Scale.extra_eq,add_zero]
        exact ⟨ha,fun g => ⟨a,by simp,hb g⟩⟩

theorem sign_height {u : Scale} {i : ℤ} {b : Bool} {w : Walk}
    (hr : FreeGroup.IsReduced ((i,b)::w)) (hu : Tracks true u ((i,b)::w))
    (hd : Tracks false u ((i,b)::w)) :
    if b then 0 < heightSum ((i,b)::w) else heightSum ((i,b)::w) < 0 := by
  induction w generalizing u i b with
  | nil => cases b <;> simp [heightSum]
  | cons p w ih =>
    obtain ⟨j,c⟩ := p
    obtain ⟨h,ht⟩ := FreeGroup.isReduced_cons_cons.mp hr
    change (i = j → b = c) at h
    cases b <;> cases c
    · have he := ih ht hu.2.2 hd.2.2
      simp only [heightSum,Bool.false_eq_true,ite_false] at he ⊢
      omega
    · simp [Tracks,count,up] at hu hd
      exact False.elim (Bool.false_ne_true (h (by omega)))
    · simp [Tracks,count,down] at hu hd
      exact False.elim (Bool.false_ne_true.symm (h (by omega)))
    · have he := ih ht hu.2.2 hd.2.2
      simp only [heightSum,ite_true] at he ⊢
      omega

theorem survives {u : Scale} {w : Walk} {d : Bool}
    (hn : w ≠ []) (hr : FreeGroup.IsReduced w) (hf : Tracks d u w) : run w ≠ 1 := by
  intro h
  have he := hf.both.2 (excessCost_zero h u)
  have hb : Tracks true u w ∧ Tracks false u w := by cases d <;> exact ⟨by assumption,by assumption⟩
  obtain ⟨⟨i,c⟩,l,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hl := sign_height hr hb.1 hb.2
  rw [(closed h).1] at hl
  split at hl <;> omega

end
end Burau4.Compass.Signal.Band
