import Proofs.CompassMatchPairing

/-! Specializing the two identities at zero, one and a free monomial recovers the individual matched coefficients. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

variable {A B C D : PM}

theorem split_plane {g : Bool} (h : ∀ x, moving g false A B C D x) :
    A = C ∧ B = D := by
  have ha := h 0
  have hb := h 1
  simp [moving] at ha hb
  exact ⟨ha,add_left_cancel (ha ▸ hb : C + B = C + D)⟩

theorem unequal (h : A+B = C) (k : A+(X : ℤ[X]) • B = C) : B = 0 := by
  have he := add_left_cancel (h.trans k.symm)
  apply smul_right_injective PM (show (1-X : ℤ[X]) ≠ 0 by
    intro hz; simpa using congrArg (eval (0 : ℤ)) hz)
  dsimp only
  rw [sub_smul,one_smul,smul_zero,sub_eq_zero]
  exact he

theorem split_line (h : ∀ x : ℤ[X], x • (A+x • B) = C+x • D) : B = 0 ∧ C = 0 := by
  have hz : C = 0 := by simpa [eq_comm] using h 0
  subst C
  have hx := h X
  rw [zero_add] at hx
  exact ⟨unequal (by simpa using h 1) (smul_right_injective PM X_ne_zero hx),rfl⟩

theorem split_axis {g : Bool} (h : ∀ x, moving g true A B C D x) :
    if g then A = 0 ∧ D = 0 else B = 0 ∧ C = 0 := by
  cases g
  · exact split_line h
  · exact (split_line (A := C) (B := D) (C := A) (D := B) (fun x => (h x).symm)).symm

namespace Frame

variable {f : Frame} {a b c m : ℕ}

theorem identities (h : ∀ k, f.returns a b c k) :
    ∃ m, ∀ e x, f.motion a b c m e x := by
  obtain ⟨m,hm,_⟩ := exact_projection (a := a) (b := b) (c := c) (f := f) (h 0)
  refine ⟨m,fun e x => ?_⟩
  have hh : ∃ U V W, ∀ y, f.motion a b c m e y ↔ quad U V W y = 0 :=
    is_quad _ _ _ _ _ _
  obtain ⟨U,V,W,hq⟩ := hh
  have hu (k : ℕ) := (hq _).mp ((returns_iff hm).mp (h k) e)
  exact (hq _).mpr (quadratic (powers (by decide : 0 < 1)) (powers (by decide : 1 < 2))
    (powers (by decide)) (hu 0) (hu 1) (hu 2) x)

theorem cells_of_id (h : ∀ e x, f.motion a b c m e x) : f.silent ∧ f.equalNorm := by
  have hp := h false
  have hl := h true
  unfold motion at hp hl
  obtain ⟨hs,ht⟩ := split_plane hp
  refine ⟨f.silent_of ?_,f.crossed (same hs) (same ht)⟩
  have he := split_axis hl
  simpa only [lift,smul_eq_zero,pow_ne_zero _ (X_ne_zero (R := ℤ)),sign_ne,false_or] using he

end Frame

end
end Burau4.Compass.Match
