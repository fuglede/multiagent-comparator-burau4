import Proofs.CompassMatchBands

/-! Shorten three separated slots by six at a time. The two middle eigenspaces exchange roles when the letters are exchanged. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

def packet (t c : ℕ) (A B : PM) := lift t A + lift (t+c) B

theorem packet_eq (t c : ℕ) (A B : PM) : packet t c A B = lift t (A + lift c B) := by
  rw [packet,lift_add]
  exact (smul_add _ _ _).symm

theorem pop {n m k : ℕ} {A B : PM} (h : lift (n+k) A = lift (m+k) B) :
    lift n A = lift m B := by
  rw [add_comm n,add_comm m,lift_add,lift_add] at h
  exact smul_right_injective PM (pow_ne_zero k X_ne_zero) h

variable {A B C D : PM} {r s n m a b c : ℕ}

/-- If both left intervals carry a nonzero coefficient, each of them
must match the corresponding right interval separately. -/
theorem shrink (ha : cap r A) (hb : cap r B) (hc : cap s C) (hd : cap s D)
    (h₁ : A ≠ 0) (h₂ : B ≠ 0)
    (la : r+s < a+6) (lc : r+s < c+6)
    (he : packet n (c+6) A B = packet m (a+6) C D) :
    packet n c A B = packet m a C D ∧
      n ≤ m+s ∧ m ≤ n+r ∧ n+c ≤ m+a+s ∧ m+a ≤ n+c+r := by
  obtain ⟨hl,hh,ht⟩ := (ha.shift n).matching (hb.shift (n+(c+6))) (hc.shift m)
    (hd.shift (m+(a+6))) he (lift_ne n h₁) (lift_ne _ h₂) la lc
  rw [← add_assoc,← add_assoc m] at hh
  exact ⟨congrArg₂ (· + ·) hl (pop hh),by omega⟩

theorem offset (ha : cap r A) (hb : cap r B) (hc : cap s C) (hd : cap s D)
    (la : r < c+6) (lc : s < a+6)
    (hl : m+s < n) (hh : m+a+6+s < n+c+6)
    (he : packet n (c+6) A B = packet m (a+6) C D) :
    packet n c A B = packet (m+6) a C D := by
  have hz : lift m C = 0 := by
    by_contra ht
    have := (hc.shift m).hit (hd.shift (m+(a+6))) (ha.shift n) (hb.shift (n+(c+6)))
      he.symm ht (by omega)
    omega
  have hy : lift (n+(c+6)) B = 0 := by
    by_contra ht
    have := (hb.shift (n+(c+6))).hit (ha.shift n) (hc.shift m) (hd.shift (m+(a+6)))
      ((add_comm _ _).trans he) ht (by omega)
    omega
  have hp : C = 0 := by_contra fun ht => lift_ne m ht hz
  have hq : B = 0 := by_contra fun ht => lift_ne _ ht hy
  subst C B
  simpa [packet,lift_zero,add_assoc,add_comm (6 : ℕ)] using he


/-- Cost of the indicated eigenspace. True selects the line. -/
def cost (g e : Bool) (b : ℕ) := if g == e then 0 else b

def fee (g : Bool) := 6 + cost g false 6

theorem unbump {i j : ℕ} (h : packet n c A B = packet (m+i) a C D)
    (hi : j+i = n) : packet j c A B = packet m a C D := by
  rw [← hi,packet_eq,packet_eq] at h
  rw [packet_eq,packet_eq]
  exact pop h

theorem charge (g : Bool) {A B C D : Bool → PM}
    (ha : ∀ e, cap r (A e)) (hb : ∀ e, cap r (B e))
    (hc : ∀ e, cap s (C e)) (hd : ∀ e, cap s (D e))
    (h₁ : A false ≠ 0) (h₂ : B false ≠ 0)
    (la : r+s < a+6) (lb : r+s < b+6) (lc : r+s < c+6)
    (he : ∀ e, packet (n+6+cost g e (b+6)) (c+6) (A e) (B e) =
      packet m (a+6) (C e) (D e)) :
    ∀ e, packet (n+cost g e b+fee g) c (A e) (B e) =
      packet m a (C e) (D e) := by
  obtain ⟨hp,hs⟩ := shrink (ha false) (hb false) (hc false) (hd false)
    h₁ h₂ la lc (he false)
  rintro (_|_)
  · rwa [show n + cost g false b + fee g = n + 6 + cost g false (b+6) by
      cases g <;> simp [cost,fee]; omega]
  · have hh := he true
    cases g
    · simp [cost] at hs hh
      have ht := offset (ha true) (hb true) (hc true) (hd true)
        (by omega) (by omega) (by omega) (by omega) hh
      simp [cost,fee]
      exact unbump ht (by omega)
    · simp [cost] at hs hh
      have ht := offset (hc true) (hd true) (ha true) (hb true)
        (by omega) (by omega) (by omega) (by omega) hh.symm
      simpa [cost,fee,add_assoc] using ht.symm
end
end Burau4.Compass.Match
