import Proofs.CompassBandDirections

/-! Every kernel word must leave every integral band at least twice in each direction. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

theorem repeated {v : Walk} (hn : Y v ≠ 1) (hk : folded (Y v) = 1) (d : Bool) :
    2 ≤ (outside d v).length ∧ 3 ≤ part d gap v := by
  obtain ⟨w,rfl⟩ := label_onto v
  have he : run w = 1 := by
    apply (plain_kernel _).mp
    exact (Nielsen.reword_ker [.swapBasis] _).mp ((rho_eq_one_iff _).mpr hk)
  have hc : Collected (TurnCollection.embed (Y (label w))) (2*radius (label w)) := by
    simpa [Y] using collect_plain (label w) TurnCollection.start
  have hh : rep (TurnCollection.embed (Y (label w))) = 1 := by
    rw [ReflectionWords.extendedFolded_inl]; exact hk
  have hr := collected_bound hc hh
    (fun e => hn (SemidirectProduct.inl_injective (e.trans (map_one _).symm)))
  have hm := matched_label he
  refine ⟨?_,hm.both (by omega) d⟩
  by_contra! h
  exact hn (few_free hm d (by omega) hk)

def Wide (w : Walk) : Prop :=
  ∀ m r : ℤ, ∀ d : Bool,
    2 ≤ (outside d (slide m r (label w))).length ∧
    3 ≤ part d gap (slide m r (label w))

theorem wide {w : Walk} (hn : w ≠ []) (hr : FreeGroup.IsReduced w)
    (h : run w = 1) : Wide w := by
  intro m r d
  obtain ⟨a,b⟩ := shifted_kernel hn hr h m r
  exact repeated a ((rho_eq_one_iff _).mp b) d

structure Remaining (w : Walk) : Prop extends Candidate w where
  cubes_zero : cubes w = 0
  weighted_zero : weighted w = 0
  wide : Wide w

theorem remaining {w : Walk} (hw : Candidate w) (h : run w = 1) : Remaining w :=
  ⟨hw,zero_cubes h,zero_weighted h,wide hw.nonempty hw.reduced h⟩

theorem kernel_remaining {x : Braid} (hn : x ≠ 1) (hx : rho x = 1) :
    ∃ w : Walk, Remaining w ∧ run w = 1 ∧ braid (FreeGroup.mk w) = x := by
  obtain ⟨w,hw,h,rfl⟩ := kernel_candidate hn hx
  exact ⟨w,remaining hw h,h,rfl⟩

theorem faithful_iff_remaining :
    Function.Injective rho ↔ ∀ w : Walk, Remaining w → run w ≠ 1 := by
  rw [faithful_iff_candidates]
  exact ⟨fun h w c => h w c.toCandidate,fun h w c he => h w (remaining c he) he⟩

end
end Burau4.Compass.Signal.Band
