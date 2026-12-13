import Proofs.CompassGateZigzag

/-! Combine the two-shear criterion with the width exclusion at all cyclic cuts. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame Flank

theorem Zigzag.detect {q : ℤ} {w : Walk} (h : Zigzag q w) (a : 3 ≤ w.length) :
    rho (foldFree (Y w)) ≠ 1 := by
  cases h with
  | start _ => simp at a
  | more t h b => rw [Y_cons]; exact zig_detect t h b _

def Survives (w : Walk) := ∀ u v : Walk, w=u++v → ∀ q : ℤ, ¬Zigzag q (v++u)

theorem survives {w : Walk} (h : Minimum w) (a : 3 ≤ w.length) : Survives w := by
  rintro u v rfl q t
  have hh : X (Y (v++u))=X 1 := by rw [h.rotate.kernel.2,X_one]
  apply t.detect
  · rw [List.length_append] at a ⊢
    omega
  · rw [rho_eq.mp hh,map_one,map_one]

def testWord (w : Walk) := Flank.translate (-1) (Flank.anchored w)

structure Remaining (w : Walk) : Prop where
  old : Boundary w
  cyclic : Survives (Flank.anchored w)

theorem Remaining.deep {w : Walk} (h : Remaining w) : Deep (testWord w) := by
  refine ⟨?_,translate_reduced _ h.old.reduced,-2,false,?_,by decide⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    change q.1 + -1 < 0
    rcases List.mem_cons.mp hq with rfl|u
    · decide
    have := h.old.levels q u
    omega
  · exact List.mem_map.mpr ⟨(-1,false),by simp [Flank.anchored],rfl⟩

theorem unfaithful_iff_remaining :
    (∃ b : Braid, b≠1 ∧ rho b=1) ↔ ∃ w, Remaining w ∧ zero (Y (testWord w)) := by
  constructor
  · intro h
    obtain ⟨w,n,a⟩ := negative_minimum h
    have t : Minimum (testWord w) :=
      a.conjugate _ (Flank.translated (-1) (Flank.anchored w)) (by simp [testWord,Flank.translate,Flank.anchored])
    have b := boundary n a.reduced (anchor_hit a)
    refine ⟨w,⟨b,survives a ?_⟩,by simp [zero,t.kernel.2]⟩
    have := b.short
    rw [Flank.anchored,List.length_cons]; omega
  · rintro ⟨w,h,e⟩
    exact ⟨_,h.deep.witness e⟩

theorem faithful_iff_remaining :
    Function.Injective rho ↔ ∀ w, Remaining w → ¬zero (Y (testWord w)) := by
  constructor
  · intro h w a
    exact faithful_iff_zero.mp h _ a.deep
  intro h
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro b hb
  by_contra hn
  obtain ⟨w,a,e⟩ := unfaithful_iff_remaining.mp ⟨b,hn,hb⟩
  exact h w a e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
