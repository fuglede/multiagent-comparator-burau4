import Proofs.CompassGapOrderGap

/-! Unit rises between like signs preserve the ordering even when the leading coefficient changes. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise
noncomputable section

variable {v : Col} {h k : ℤ}

theorem delta_peak {j : ℤ} (e : Col.Peak (UnitRise.defect v) j) : Col.Peak (UnitRise.delta v) j :=
  e.add (e.shift (-1)).cap (by omega)

theorem Gap.straight (a : Gap v) (x : Col.Peak v.x h)
    (u : Col.Peak (Col.step (pivot false k v)).c (h+1)) :
    Gap (Col.step (pivot false k v)) := by
  let z := pivot false k v
  obtain ⟨j,f,t⟩ := a (1+k)
  have g : Col.Peak (UnitRise.defect z) j := by
    change Col.Peak (T 1*(T k*v.y)+v.c) _
    rw [← mul_assoc,← T_add]; exact f
  have y : Col.Peak (T (1+k)*(Col.step z).y) (h+1) := by
    change Col.Peak (T (1+k)*(T (-k)*v.x)) _
    rw [shift_back,add_comm h 1]; exact x.shift _
  have l : Col.Peak (T (1+k)*(Col.step z).y+(Col.step z).c) j := by
    rw [step_passive,show z.x=T (-k)*v.x from rfl,← mul_assoc,← T_add,add_neg_cancel,
      T_zero,one_mul,show z.c=v.c from rfl]
    exact (delta_peak g).after (t.shift 1) (by omega)
  exact at_shift u y l (active_cap g.cap)



theorem Gap.switch (a : Gap v) : Gap (Col.step (pivot true (-1) v)) := by
  let z := pivot true (-1) v
  have g : UnitRise.defect z=v.x+v.c := by
    change T 1*(T (-1)*v.x)+v.c=v.x+v.c
    rw [← mul_assoc,Col.unit_T,one_mul]
  intro s
  obtain ⟨j,f,t⟩ := a s
  have l : Col.Cap (UnitRise.defect z) (j-2) := by rw [g]; exact t
  refine ⟨1+j,?_,(active_cap l).mono (by omega)⟩
  have u : T s*(Col.step z).y+(Col.step z).c =
      T 1*(T s*v.y+v.c)+UnitRise.delta z := by
    rw [update_c,show (Col.step z).y=T 1*v.y by
      change T (- -1)*v.y=T 1*v.y; rw [neg_neg],show z.c=v.c from rfl,
      mul_add,← add_assoc,mul_left_comm (T s)]
  rw [u]
  exact (f.shift 1).add (delta_cap l) (by omega)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.GapOrder
