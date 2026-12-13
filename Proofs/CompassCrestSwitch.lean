import Proofs.CompassCrestFall

/-! An increasing magnitude matters only at a change of orientation between two short runs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

variable {v : Col} {h i a b m k : ℤ}

theorem Good.switch (g : Good v m) (hk : 3 ≤ k) :
    let w := Col.step (Col.step (pivot true (-k) v))
    Live w ∧ (k ≤ m → Good w k) := by
  obtain ⟨h,a,f,l⟩ := g
  let u := Col.step (pivot true (-k) v)
  have t : Face u (h+1) a := fall_face f l true (by omega)
  have short (e : Col.Cap u.y h) : Stable (Col.step u) :=
    (show Live u from ⟨_,_,t,by rwa [add_sub_cancel_right]⟩).next
  rcases l with e|⟨j,r,z,q⟩
  · have s : Stable (Col.step u) := by
      apply short
      change Col.Cap (T (- -k)*v.y) _
      rw [e,mul_zero]
      exact cap_zero _
    exact ⟨(s k).live,fun _ => s k⟩
  have y : Mark u.y (k+j) r := by
    change Mark (T (- -k)*v.y) _ _
    rw [neg_neg]; exact z.shift k
  rcases lt_trichotomy (k+j) (h+1) with e|e|e
  · have s := short (y.cap.mono (by omega))
    exact ⟨(s k).live,fun _ => s k⟩
  · rw [e] at y
    have s := switch_tie t y (by omega)
    exact ⟨(s k).live,fun _ => s k⟩
  · have hr : r≠0 := by intro d; rw [d,mul_zero] at q; omega
    exact ⟨⟨_,_,higher y t.c hr e,t.x.cap.mono (by omega)⟩,fun hkm =>
      (switch_far t y (by omega) e).weaken (by omega)⟩

theorem Good.fall_block (g : Good v m) (d : Bool) (hk : 3 ≤ k) {j : ℕ} (hj : 2 ≤ j) :
    let w := Col.run j (pivot d (-k) v)
    Live w ∧ (2 < j → Stable w) ∧ (d = true → k ≤ m → Good w k) ∧
      (d = false → Good w (k+1)) := by
  have tt (u : Col) (e : Live u) : 2 < j → Stable (Col.run (j-2) u) :=
    fun h => e.more (by omega)
  rw [show j=j-2+1+1 by omega,Col.run,Function.iterate_succ_apply,Function.iterate_succ_apply]
  by_cases hj' : 2 < j
  · have s : Stable (Col.run (j-2) (Col.step (Col.step (pivot d (-k) v)))) := by
      apply tt _ _ hj'
      cases d
      · exact (g.straight (by omega : 2 ≤ k)).live
      · exact (g.switch hk).1
    exact ⟨(s k).live,fun _ => s,fun _ _ => s k,fun _ => s (k+1)⟩
  rw [show j-2=0 by omega]
  cases d
  · have s := g.straight (by omega : 2 ≤ k)
    exact ⟨s.live,by omega,by simp,fun _ => s⟩
  · exact ⟨(g.switch hk).1,by omega,fun _ => (g.switch hk).2,by simp⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
