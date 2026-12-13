import Proofs.CompassPivotRelative

/-! Normalizing by the scanned first moment produces a division-free test for equality of line images. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

variable {l r : List Bool}

theorem mixed (u v : List Bool) (k : ℕ) :
    (-1 : ℤ)^u.length * (-1)^v.length * eval 1 (derivative (phase v k * link u)) =
    moment u + (k : ℤ) := by
  have hs (w : List Bool) : ((-1 : ℤ)^w.length)^2 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
  rw [derivative_mul,eval_add,eval_mul,eval_mul,phase_one,link_one,moment]
  linear_combination ((-1 : ℤ)^v.length * eval 1 (derivative (phase v k))) *
      hs u + ((-1 : ℤ)^u.length * eval 1 (derivative (link u))) * hs v + phase_deriv v k

theorem sameLine.balance (h : sameLine l r true) :
    ∃ k : ℕ, phase r (r.length+1) • OpenSlot.rightSide l = phase l k • OpenSlot.rightSide r ∧
      moment l + (r.length+1 : ℕ) = moment r + k ∧ k ≤ r.length+1+(l.length+1) := by
  obtain ⟨k,hn,hk⟩ := h.phase_eq
  have he : phase r (r.length+1) * link l = phase l k * link r := by
    rw [← OpenSlot.overlap_link,← OpenSlot.overlap_link,OpenSlot.overlap,OpenSlot.overlap,
      ← read_smul,← read_smul]
    exact congrArg (OpenSlot.read true) hk
  have hm := mixed l r (r.length+1)
  rw [he,mul_comm ((-1 : ℤ)^l.length),mixed] at hm
  exact ⟨k,hk,hm.symm,hn⟩

def offset (l r : List Bool) := ((scanMoment l).2.2.2 - (scanMoment r).2.2.2).toNat

def agrees (l r : List Bool) :=
  phase r (offset r l) • OpenSlot.rightSide l = phase l (offset l r) • OpenSlot.rightSide r

theorem sameLine.agrees (h : sameLine l r true) : Pivot.agrees l r := by
  obtain ⟨k,hk,hm,_⟩ := h.balance
  let a := min (r.length+1) k
  have hi : offset r l + a = r.length + 1 := by
    simp [offset,scanMoment_spec,a]; omega
  have hj : offset l r + a = k := by
    simp [offset,scanMoment_spec,a]; omega
  apply smul_right_injective PM (pow_ne_zero a (X_ne_zero (R := ℤ)))
  have hp (w : List Bool) (n : ℕ) : X^a * phase w n = phase w (n+a) := by
    rw [phase,phase,pow_add]; ring
  dsimp only
  rw [← mul_smul,← mul_smul,hp,hp,hi,hj,hk]

theorem agrees_iff : agrees l r ↔ sameLine l r true :=
  ⟨fun h => ⟨phase r (offset r l),phase l (offset l r),by simp [phase],by simp [phase],h⟩,
    sameLine.agrees⟩

end
end Burau4.Compass.Pivot
