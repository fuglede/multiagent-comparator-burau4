import Proofs.CompassMatchCut

/-! Reassemble projected identities into a shorter return. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

theorem cap.sign {k : ℕ} {A : PM} (h : cap k A) (t : ℤ) :
    cap k (Polynomial.C t • A) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul]
  exact natDegree_mul_le.trans (by simpa using h i j)

theorem signed_packet (n a : ℕ) (A B : PM) (t : ℤ) :
    Polynomial.C t • packet n a A B =
    packet n a (Polynomial.C t • A) (Polynomial.C t • B) := by
  simp only [packet,lift,smul_add,smul_comm (Polynomial.C t)]

theorem move_packet (k n a : ℕ) (A B : PM) :
    lift k (packet n a A B) = packet (n+k) a A B := by
  rw [packet_eq,packet_eq,lift_swap,add_comm k]

namespace Frame

variable {f : Frame} {a b c : ℕ}

theorem projection (h : OpenSlot.Carries (f.word a b c) true) :
    ∃ (m : ℕ) (t : ℤ), ∀ e, f.splitR a b c e = Polynomial.C t • f.splitL m a e := by
  obtain ⟨m,hm⟩ := (OpenSlot.carries_iff_phase _).mp h
  refine ⟨m,(-1)^(f.word a b c).length,?_⟩
  intro e
  rw [← right_eq,h.right hm,phase,mul_smul,mul_smul_comm,mul_smul_comm,← left_eq]
  rfl

theorem rebuild {m k : ℕ} {t : ℤ}
    (h : ∀ e, lift k (f.splitR a b c e) = Polynomial.C t • f.splitL m a e) :
    OpenSlot.Carries (f.word a b c) true := by
  have he : lift k (OpenSlot.rightSide (f.word a b c)) =
      Polynomial.C t • lift m (OpenSlot.vec true) := by
    apply f.back_cancel a
    apply parts_ext f.g
    intro e
    rw [left_lift,left_lift,mul_smul_comm,mul_smul_comm,right_eq,left_eq,h]
  have hp : planePart * OpenSlot.vec true = 0 := by
    simpa [OpenSlot.Carries,pencil] using
      (OpenSlot.carries_scalar (m := []) (n := 0) (by simp [pencil,scalar]))
  apply smul_right_injective PM (pow_ne_zero k (X_ne_zero (R := ℤ)))
  change lift k (planePart * OpenSlot.rightSide _) = lift k 0
  rw [← left_lift,he,mul_smul_comm,left_lift,hp,lift_zero,lift_zero,smul_zero]



def live (f : Frame) := ∀ d, part f.g false * f.right d ≠ 0

def long (f : Frame) (a b c : ℕ) :=
  f.outer + 14 < 6*(a+1) ∧ f.outer + 14 < 6*(b+1) ∧ f.outer + 14 < 6*(c+1)

theorem contract (h : OpenSlot.Carries (f.word (a+1) (b+1) (c+1)) true)
    (hl : f.long a b c) (hn : f.live) : OpenSlot.Carries (f.word a b c) true := by
  obtain ⟨m,t,he⟩ := projection h
  have hw : f.rightBound + f.leftBound = f.outer + 14 := by
    unfold rightBound leftBound outer
    omega
  unfold long at hl
  apply rebuild (k := fee f.g) (m := m) (t := t)
  intro e
  rw [splitR,move_packet,splitL,signed_packet]
  refine charge f.g (fun i => f.right_cap i (!f.g)) (fun i => f.right_cap i f.g)
    (fun i => (f.left_cap i f.g).sign t) (fun i => (f.left_cap i (!f.g)).sign t)
    (hn _) (hn _) (by omega) (by omega) (by omega) ?_ e
  intro i
  have ht := he i
  rw [splitR,splitL,signed_packet,show f.distance (a+1) = f.distance a + 6 by
    unfold distance; omega,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ] at ht
  exact ht

end Frame
end
end Burau4.Compass.Match
