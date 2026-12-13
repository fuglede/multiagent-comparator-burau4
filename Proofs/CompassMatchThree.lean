import Proofs.CompassMatchMotion

/-! Any three returns at different common increments force a full family, hence line transport. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


theorem powers {i j : ℕ} (h : i < j) : (X^(6*i) : ℤ[X]) ≠ X^(6*j) := by
  intro he
  have ht := congrArg natDegree he
  rw [natDegree_X_pow,natDegree_X_pow] at ht
  omega

namespace Frame

variable {f : Frame} {a b c m i j : ℕ}

def returns (f : Frame) (a b c k : ℕ) :=
  OpenSlot.Carries (f.word (a+k) (b+k) (c+k)) true

theorem returns_iff (hm : moment (f.word a b c) = (m : ℤ)+1) :
    f.returns a b c i ↔ ∀ e, f.motion a b c m e (X^(6*i)) := by
  constructor
  · intro h e
    obtain ⟨k,hk,he⟩ := exact_projection h
    rw [moment_growth,hm] at hk
    have hu := he e
    rw [sign_growth,show k = m+toll f.g (6*i) by omega] at hu
    exact (f.motion_iff a b c m i e).mp hu
  · intro h
    apply rebuild (m := m+toll f.g (6*i)) (t := (-1)^(f.word a b c).length) (k := 0)
    intro e
    rw [lift,pow_zero,one_smul]
    exact (f.motion_iff a b c m i e).mpr (h e)

theorem interpolate (hi : 0 < i) (hj : i < j)
    (h : f.returns a b c 0) (h₁ : f.returns a b c i) (h₂ : f.returns a b c j) :
    ∀ k, f.returns a b c k := by
  obtain ⟨m,hm,_⟩ := exact_projection (a := a) (b := b) (c := c) (f := f) h
  intro k
  rw [returns_iff hm] at h h₁ h₂ ⊢
  intro e
  have hh : ∃ U V W, ∀ x, f.motion a b c m e x ↔ quad U V W x = 0 :=
    is_quad _ _ _ _ _ _
  obtain ⟨U,V,W,hq⟩ := hh
  exact (hq _).mpr (quadratic (powers hi) (powers hj) (powers (lt_trans hi hj))
    ((hq _).mp (h e)) ((hq _).mp (h₁ e)) ((hq _).mp (h₂ e)) _)

theorem three_transport (hi : 0 < i) (hj : i < j)
    (h : f.returns a b c 0) (h₁ : f.returns a b c i) (h₂ : f.returns a b c j) :
    f.transport :=
  long_transport (interpolate hi hj h h₁ h₂ (f.outer+15)) (by omega)

end Frame

end
end Burau4.Compass.Match
