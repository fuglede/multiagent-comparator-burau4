import Proofs.CompassBalanceIsolated

/-! After an isolated crossing all directions recover in three more crossings. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

variable {v : Col} {m k : ℤ} {n : ℕ} {d : Bool}

theorem Isolated.more (r : Isolated v m) (hm : 3≤m) (ek : |k|=m) (d : Bool) :
    Crest.Live (Col.step (Col.step (pivot d k v))) := by
  obtain ⟨h,a,f,y⟩ := r
  let u := Col.step (pivot d k v)
  have again (l : Crest.Live u) : Crest.Live (Col.step u) := (l.next 0).live
  rw [abs_eq_max_neg] at ek
  by_cases e : 0<k
  · apply again
    cases d
    · rcases y with y|⟨i,b,t,ne,hi,_⟩
      · have g := Crest.lower (v:=pivot false k v) ((y.shift k).mono (by omega)) f.c f.ne
        exact ⟨_,_,g,(f.x.shift (-k)).cap.mono (by omega)⟩
      have g := higher (v:=pivot false k v) (t.shift k) f.c ne (by omega)
      exact ⟨_,_,g,(f.x.shift (-k)).cap.mono (by omega)⟩
    · have g := higher (v:=pivot true k v) (f.x.shift k) f.c (neg_ne_zero.mpr f.ne) (by omega)
      refine ⟨_,_,g,?_⟩
      rcases y with y|⟨i,b,t,_,_,hi⟩
      · exact (y.shift (-k)).mono (by omega)
      exact (t.shift (-k)).cap.mono (by omega)
  have g : Face u (h+1) a := by
    apply Crest.lower _ (show Mark (pivot d k v).c h a by cases d <;> exact f.c) f.ne
    cases d
    · rcases y with y|⟨i,b,t,_,_,hi⟩
      · exact (y.shift k).mono (by omega)
      exact (t.shift k).cap.mono (by omega)
    exact (f.x.shift k).cap.mono (by omega)
  have ahead' (i b : ℤ) (w : Mark u.y i b) (q : b≠0) (t : h+1 < i) : Crest.Live (Col.step u) :=
    ⟨_,_,higher w g.c q t,g.x.cap.mono (by omega)⟩
  cases d
  · exact ahead' _ _ (f.x.shift (-k)) (neg_ne_zero.mpr f.ne) (by omega)
  rcases y with y|⟨i,b,t,ne,hi,_⟩
  · exact again ⟨_,_,g,(y.shift (-k)).mono (by omega)⟩
  exact ahead' _ _ (t.shift (-k)) ne (by omega)

theorem Isolated.resume (r : Isolated v m) (hm : 3≤m) (ek : |k|=m)
    (d : Bool) (hn : 3 ≤ n) : Ready (Col.run n (pivot d k v)) := by
  rw [show n=n-2+1+1 by omega,Col.run,Function.iterate_succ_apply,Function.iterate_succ_apply]
  exact ready_after (r.more hm ek d) (by omega : 0 < n-2)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
