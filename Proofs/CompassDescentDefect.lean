import Proofs.CompassDescentPower

/-! After a power, the first unmatched coefficient in the exceptional direction stays at a fixed degree. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {v : Col} {h : ℤ}

theorem minor_forms (x : v.x=0) (y : v.y=0) (c : Col.Peak v.c h) :
    Col.Peak (Col.flat v) h ∧ Col.Peak (minus v) h := by
  simp only [Col.flat,minus,x,y,mul_zero,zero_add]
  have u := peak_one.add (peak_T (-1)).cap (by decide)
  have z := (peak_T 1).add (peak_T (-1)).cap (by decide)
  simpa only [zero_add,show (-1:ℤ)+1=0 by decide] using
    And.intro (u.mul c) ((z.shift (-1)).mul c)

theorem power_aux (x : v.x=0) (y : v.y=0) (c : Col.Peak v.c h) (n : ℕ) :
    Col.Peak (T 1*(Col.run (n+1) v).y+(Col.run (n+1) v).c) (h+1) := by
  obtain ⟨f,g⟩ := minor_forms x y c
  have t : Col.Peak (Col.aux (Col.run (n+1) v)) h := by
    refine peak_cancel (i:=h) (j:=h) (peak_one.neg.after (peak_T (-1)).cap (by decide)) ?_ (zero_add h)
    rw [(forms_diff (Col.run (n+1) v)).2.1,minus_run,flat_run]
    have z := g.shift (-((n+1 : ℕ) : ℤ))
    exact f.neg.after z.cap (by omega)
  have u := t.shift 1
  rwa [Col.aux,mul_add,← mul_assoc,Col.unit_T,one_mul,add_comm (1:ℤ) h] at u

theorem plain_aux (b : Bool) (q : Parity.Letter) (n : ℕ) :
    let a := Parity.side b (point q (powerTail q n))
    Col.Peak (T 1*a.y+a.c) (height b []+1) := by
  obtain ⟨x,y,c⟩ := start_side b
  rw [plain_side]
  exact power_aux x y c n

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
