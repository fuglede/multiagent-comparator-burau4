import Proofs.CompassUnitShape

/-! With unit leading coefficients an increase by one forces the incoming coordinate below the last. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess
noncomputable section

variable {v : Col} {h s j k : ℤ} {y : R}

theorem no_tie (c : Mark v.c h 1) (u : Mark v.y h (-1)) :
    ¬Col.Peak (Col.step v).c (h+1) := by
  obtain ⟨_,x⟩ := jet u
  obtain ⟨_,z⟩ := jet c
  have g := (Balance.refresh x z).c
  rw [neg_add_cancel] at g
  intro t
  have := t.le g.drop.cap
  omega

theorem aligned.lower (a : aligned y h s) (c : Mark v.c h 1)
    (e : v.y=T k*y) (l : Col.Peak (Col.step v).c (h+1)) :
    y=0 ∨ k<s := by
  rcases a with z|a
  · exact .inl z
  right
  have t := a.shift (k-s)
  rw [← mul_assoc,← T_add,sub_add_cancel,← e] at t
  by_contra! p
  rcases p.eq_or_lt with rfl|u
  · rw [sub_self,zero_add] at t
    exact no_tie c t l
  have := l.unique (dominant (t.peak (by decide)) c.cap (by omega)).2
  omega

theorem aligned.defect (a : aligned y h s) (c : Mark v.c h 1)
    (e : v.y=T k*y) (l : y=0 ∨ k<s) :
    PosAt (UnitRise.defect v) h ∨ UnitRise.defect v = T s*y + v.c := by
  rw [UnitRise.defect,e,← mul_assoc,← T_add]
  by_cases d : 1+k=s
  · exact .inr (by rw [d])
  left
  have g : Col.Cap (T (1+k)*y) (h-1) := by
    rcases l with rfl|u
    · rw [mul_zero]; exact cap_zero _
    have f := a.cap.shift (1+k-s)
    rw [← mul_assoc,← T_add,sub_add_cancel] at f
    exact f.mono (by omega)
  rw [add_comm]
  exact ⟨_,smaller c g (by omega),by decide⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
