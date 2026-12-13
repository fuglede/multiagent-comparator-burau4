import Proofs.CompassMatchSeparation

/-! An alternating triple of long blocks in any return forces line transport at the last block or at the last connector. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

variable {A B C D : Bool → PM} {r s n m a b c k : ℕ}

theorem split_long (g : Bool)
    (ha : ∀ e, cap r (A e)) (hb : ∀ e, cap r (B e))
    (hc : ∀ e, cap s (C e)) (hd : ∀ e, cap s (D e))
    (h₁ : A false ≠ 0) (h₂ : B false ≠ 0)
    (la : r+s < a) (lb : r+s < b) (lc : r+s < c)
    (he : ∀ e, packet (n+cost g e b) c (A e) (B e) =
      packet m a (sign k • C e) (sign k • D e)) :
    colNorm (A false) = colNorm (C false) ∧ colNorm (B false) = colNorm (D false) ∧
    (if g then A true = 0 ∧ D true = 0 else B true = 0 ∧ C true = 0) := by
  obtain ⟨hl,hh,hs⟩ := ((ha false).shift (n+cost g false b)).matching
    ((hb false).shift (n+cost g false b+c)) (((hc false).sign _).shift m)
    (((hd false).sign _).shift (m+a)) (he false) (lift_ne _ h₁) (lift_ne _ h₂) la lc
  refine ⟨same hl,same hh,?_⟩
  have ht := he true
  cases g
  · simp [cost] at hs ht
    obtain ⟨hz,hy⟩ := isolated (ha true) (hb true) ((hc true).sign _) ((hd true).sign _)
      (by omega) (by omega) (by omega) (by omega) ht
    exact ⟨hz,(smul_eq_zero.mp hy).resolve_left (sign_ne _)⟩
  · simp [cost] at hs ht
    obtain ⟨hz,hy⟩ := isolated ((hc true).sign _) ((hd true).sign _) (ha true) (hb true)
      (by omega) (by omega) (by omega) (by omega) ht.symm
    exact ⟨hy,(smul_eq_zero.mp hz).resolve_left (sign_ne _)⟩

namespace Frame

variable {f : Frame}

theorem silent_of (f : Frame)
    (h : if f.g then part f.g true * f.right (!f.g) = 0 ∧ part f.g true * f.left (!f.g) = 0
      else part f.g true * f.right f.g = 0 ∧ part f.g true * f.left f.g = 0) : f.silent := by
  unfold silent
  cases hg : f.g <;> simp [hg] at h <;> exact h

theorem long_transport (h : OpenSlot.Carries (f.word a b c) true)
    (hl : f.outer + 14 < min (6*a) (min (6*b) (6*c))) : f.transport := by
  apply inactive
  intro hn
  obtain ⟨m,_,he⟩ := exact_projection h
  have hw : f.rightBound + f.leftBound = f.outer + 14 := by
    unfold rightBound leftBound outer
    omega
  simp only [splitR,splitL,sign,signed_packet] at he
  obtain ⟨ha,hb,hc⟩ := split_long (n := f.distance a) (m := m) (k := (f.word a b c).length)
    (a := 6*a) (b := 6*b) (c := 6*c) f.g
    (fun e => f.right_cap e (!f.g)) (fun e => f.right_cap e f.g)
    (fun e => f.left_cap e f.g) (fun e => f.left_cap e (!f.g))
    (hn _) (hn _) (by omega) (by omega) (by omega) he
  exact obstruction (f.silent_of hc) (f.crossed ha hb) hn

end Frame

end
end Burau4.Compass.Match
