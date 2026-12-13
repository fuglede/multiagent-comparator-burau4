import Proofs.CompassPivotCycle

/-! Normalize the link by its expected signed Q power. Terminal P's, reversal and pivot changes preserve this scalar. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

structure Share (u v : List Bool) : Prop where
  link_eq : unit v * link u = unit u * link v
  letter : false ∈ v ↔ false ∈ u

variable {u v w : List Bool}

theorem Share.refl (u : List Bool) : Share u u := ⟨rfl,Iff.rfl⟩
theorem Share.symm (h : Share u v) : Share v u := ⟨h.link_eq.symm,h.letter.symm⟩

theorem Share.trans (h : Share u v) (g : Share v w) : Share u w := by
  refine ⟨?_,g.letter.trans h.letter⟩
  apply mul_left_cancel₀ (unit_ne v)
  linear_combination unit w * h.link_eq + unit u * g.link_eq

theorem prepend (w : List Bool) : Share w (true::w) := by
  refine ⟨?_,by simp⟩
  rw [show link (true::w) = -link w from bridge_left _ _,mul_neg,
    show unit (true::w) = -unit w by simp [unit,phase,pow_succ],neg_mul]

theorem append (w : List Bool) : Share w (w++[true]) := by
  refine ⟨?_,by simp⟩
  rw [show link (w++[true]) = -link w from bridge_right _ _,mul_neg,
    show unit (w++[true]) = -unit w by simp [unit,phase,pow_succ],neg_mul]

theorem mirror (w : List Bool) : Share w w.reverse :=
  ⟨by simp [Cusp.link_reverse,unit,phase],by simp⟩

theorem share_move (a : Bool) (w : List Bool) : Share w (move a w) := by
  have he : Share w (w++endPad a w) := by
    unfold endPad
    split
    · exact append w
    · simpa using Share.refl w
  refine he.trans ⟨(move_at _ _).link_eq,?_⟩
  rw [move,has,read_parse]

theorem Share.jet_eq (h : Share u v) :
    moment u - u.count false = moment v - v.count false := by
  have hh := jet u v
  rw [h.link_eq,mul_comm ((-1 : ℤ)^u.length),jet] at hh
  omega

theorem Share.returns (h : Share u v) :
    OpenSlot.Carries u true ↔ OpenSlot.Carries v true := by
  have he := congrArg Match.rating h.link_eq
  rw [Match.rating_mul,Match.rating_mul,unit_rating,unit_rating,one_mul,one_mul,
    ← OpenSlot.overlap_link,← OpenSlot.overlap_link] at he
  have hu (z : List Bool) : OpenSlot.Carries z true ↔ Match.rating (OpenSlot.overlap z true) = Match.delta :=
    Match.off_iff (Match.norm_word _) true true
  rw [hu,hu,he]

end
end Burau4.Compass.Pivot
