import Proofs.CompassUnitUnique

/-! A shift independent ordering of the two cancellations at a column. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise
noncomputable section

def Gap (v : Col) := ∀ k : ℤ, ∃ j : ℤ, Col.Peak (T k*v.y+v.c) j ∧ Col.Cap (v.x+v.c) (j-2)

variable {v : Col} {h s j k i : ℤ} {y c : R}

theorem Gap.conflict (a : Gap v) (e : Gap (pivot true k v)) : False := by
  obtain ⟨i,u,l⟩ := a (-k)
  obtain ⟨j,g,t⟩ := e (-k)
  change Col.Peak (T (-k)*(T k*v.x)+v.c) j at g
  rw [← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul] at g
  have := g.le l
  have := u.le t
  omega

theorem unaligned (x : Col.Peak (T s*y) h) (z : Col.Peak c h) (n : k≠s) :
    ∃ j, Col.Peak (T k*y+c) j ∧ h ≤ j := by
  have f := x.shift (k-s)
  rw [← mul_assoc,← T_add,sub_add_cancel] at f
  rcases lt_or_gt_of_ne n with u|u
  · exact ⟨_,z.after f.cap (by omega),le_rfl⟩
  exact ⟨_,f.add z.cap (by omega),by omega⟩

theorem at_shift (z : Col.Peak v.c h) (x : Col.Peak (T s*v.y) h)
    (u : Col.Peak (T s*v.y+v.c) j) (g : Col.Cap (v.x+v.c) (j-2)) : Gap v := by
  have t := u.le (x.cap.add z.cap le_rfl le_rfl)
  intro k
  by_cases e : k=s
  · exact ⟨_,by rw [e]; exact u,g⟩
  obtain ⟨i,p,f⟩ := unaligned x z e
  exact ⟨i,p,g.mono (by omega)⟩



theorem ordered_gap (a : Ordered v h) : Gap v := by
  obtain ⟨s,j,u⟩ := a
  rcases u.y with z|f
  · intro k
    have t := u.lead.peak
    rw [z,mul_zero] at t ⊢
    exact ⟨_,t,u.behind⟩
  exact at_shift (u.c.peak (by decide)) (f.peak (by decide)) u.lead.peak u.behind

theorem sufficient (e : Col.Cap (v.x+v.c) (i-1))
    (n : ∀ k, ¬Col.Cap (T k*v.y+v.c) i) : Gap v := by
  intro k
  have t : T k*v.y+v.c ≠ 0 := by
    intro z; exact n k (by rw [z]; exact cap_zero _)
  obtain ⟨j,l,f,_⟩ := finite_ends t
  have g : Col.Peak (T k*v.y+v.c) j := f.hi
  have r : i<j := lt_of_not_ge (fun h => n k (g.cap.mono h))
  exact ⟨j,g,e.mono (by omega)⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
