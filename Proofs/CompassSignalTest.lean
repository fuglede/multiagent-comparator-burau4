import Proofs.CompassSignalRows

/-! An all-length criterion using a signed height and six integer counts. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

theorem run_peaks (w : Walk) : Peaks (run w) (heightSum w • (1 : Fin 3)) (count w) := by
  induction w with
  | nil =>
    have h (i : Fin 3) : Peak ((1 : M) i) i 0 := by
      exact ⟨⟨0,by simp⟩,fun j hj => by simp [Ne.symm hj]⟩
    rw [heightSum,zero_smul,count,run]
    exact ⟨h 0,h 1,h 2⟩
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · rw [heightSum,sub_smul,one_smul,run,count]; exact ih.backward_step _
    · rw [heightSum,add_smul,one_smul,run,count]; exact ih.forward_step _

theorem equal_count {u v : Walk} (h : run u = run v) : count u = count v := by
  have p := run_peaks u
  rw [h,equal_height h] at p
  have x := p.fst.unique (run_peaks v).fst
  have y := p.snd.unique (run_peaks v).snd
  obtain ⟨a,b,c,d⟩ := equal_moments h
  exact Counts.mk.injEq .. |>.mpr ⟨a,b,c,d,x,y⟩

theorem closed {w : Walk} (h : run w = 1) : heightSum w = 0 ∧ count w = start :=
  ⟨equal_height (v := []) h,equal_count (v := []) h⟩

def Possible (w : Walk) : Prop :=
  w ≠ [] ∧ FreeGroup.IsReduced w ∧ heightSum w = 0 ∧ count w = start

theorem decode_walk (w : Walk) (hn : w ≠ []) (hr : FreeGroup.IsReduced w) (h : run w = 1) :
    braid (FreeGroup.mk w) ≠ 1 ∧ rho (braid (FreeGroup.mk w)) = 1 := by
  refine ⟨?_,(braid_iff _).mpr ((run_one _).mp h)⟩
  intro he
  have ht := congrArg FreeGroup.toWord (braid_injective (he.trans (map_one braid).symm))
  rw [FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp hr,FreeGroup.toWord_one] at ht
  exact hn ht

theorem encode_walk {x : Braid} (hne : x ≠ 1) (hx : rho x = 1) :
    ∃ w : Walk, Possible w ∧ run w = 1 ∧ braid (FreeGroup.mk w) = x := by
  obtain ⟨v,⟨hv,he⟩,_⟩ := from_kernel hx
  have h : run v.toWord = 1 := (run_one _).mpr (by rwa [FreeGroup.mk_toWord])
  have he' : braid (FreeGroup.mk v.toWord) = x := by rwa [FreeGroup.mk_toWord]
  refine ⟨_,⟨?_,FreeGroup.isReduced_toWord,closed h⟩,h,he'⟩
  intro e
  rw [e] at he'
  exact hne (he'.symm.trans (map_one braid))

theorem faithful_iff_walks :
    Function.Injective rho ↔ ∀ w : Walk, Possible w → run w ≠ 1 := by
  constructor
  · intro h w hw he
    obtain ⟨hn,hk⟩ := decode_walk w hw.1 hw.2.1 he
    exact hn (h (hk.trans (map_one rho).symm))
  · intro h
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    change x = 1
    by_contra hn
    obtain ⟨w,hw,he,_⟩ := encode_walk hn hx
    exact h w hw he

end
end Burau4.Compass.Signal
