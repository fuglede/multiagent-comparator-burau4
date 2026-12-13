import Proofs.CompassResolveHead

/-! In the eigenform basis the Hermitian norm bounds the interference between opposite ends. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes
noncomputable section

variable {v w : Col} {q : Modulus} {p f a b i j h k l : ℤ} {d : Bool}

theorem norm_input (e : Descent.Orbit v) :
    v.x*v.dual.x + v.y*v.dual.y - Modes.spread*(v.c*v.dual.c) = Sides.S := by
  have t : Modes.spread*T 1 = -Sides.S := by
    rw [Modes.spread,add_mul,one_mul,← T_add,Sides.S,neg_add,neg_neg,neg_neg]; rfl
  change v.x*invert v.x+v.y*invert v.y-Modes.spread*(v.c*(T 1*invert v.c))=_
  rw [mul_left_comm v.c,← mul_assoc Modes.spread,t,neg_mul,sub_neg_eq_add]
  exact e.norm

def weight : R := T 1+T (-1)

theorem weight_peak : Col.Peak weight 1 := long_mark.peak (by decide)

theorem forms_norm (v w : Col) :
    Col.plus v*Col.minus w + Col.minus v*Col.plus w - weight*(Col.flat v*Col.flat w) =
    (2-weight)*(v.x*w.x+v.y*w.y-Modes.spread*(v.c*w.c)) := by
  simp only [Col.plus,Col.flat,Col.minus,Modes.spread,Modes.powers,weight]
  linear_combination (2*v.y*w.y+(T 1+T (-1))*(v.y*w.c+v.c*w.y) +
    (2*T 1+2*T (-1)-2)*v.c*w.c)*Col.unit_T

theorem norm_eq (e : Descent.Orbit v) :
    Col.plus v*Col.minus v.dual + Col.minus v*Col.plus v.dual -
      weight*(Col.flat v*Col.flat v.dual) = (2-weight)*Sides.S := by
  rw [forms_norm,norm_input e]

theorem dual_flat (v : Col) : Col.flat v.dual = invert (Col.flat v) := by
  simp only [Col.flat,Col.dual,map_add,map_mul,map_one,invert_T,neg_neg]
  rw [← mul_assoc (1+T (-1)),add_mul,one_mul,← T_add,neg_add_cancel,T_zero,add_comm (T 1 : R)]



structure Gap (v : Col) (p f : ℤ) : Prop where
  up : Col.Peak (Col.plus v) p
  flat : Col.Peak (Col.flat v) f
  low : Col.Cap (Col.minus v) (f-1)
  diff : f+3≤p

theorem Gap.reg (e : Gap v p f) : Col.Regular v (p-1) := by
  apply recover_regular
  · rw [sub_add_cancel]; exact e.up
  · exact e.flat.cap.mono (by have := e.diff; omega)
  exact e.low.mono (by have := e.diff; omega)

theorem Gap.quiet (e : Gap v p f) : Quiet v := ⟨_,e.flat,e.low⟩

def CrossBound (v : Col) := Col.Cap
  (Col.plus v*Col.minus v.dual+Col.minus v*Col.plus v.dual -
      weight*(Col.flat v*Col.flat v.dual)) 2

theorem norm_bound (e : Descent.Orbit v) : CrossBound v := by
  unfold CrossBound
  rw [norm_eq e,sub_eq_add_neg,show (2:R)=1+1 by norm_num]
  have z : Col.Cap (1+1 : R) 0 := peak_one.cap.add peak_one.cap le_rfl le_rfl
  have t : Col.Cap Sides.S 1 := by
    rw [Sides.S]
    exact (peak_T 1).cap.neg.add (peak_T (-1)).cap.neg le_rfl (by decide)
  exact (z.add weight_peak.cap.neg (j:=1) (by decide) le_rfl).mul t

theorem CrossBound.dual (e : CrossBound v) : CrossBound v.dual := by
  unfold CrossBound at *
  rw [Col.dual_dual,mul_comm (Col.plus v.dual),mul_comm (Col.minus v.dual),
      mul_comm (Col.flat v.dual),add_comm]
  exact e

theorem Gap.cross (e : Gap v p f) (r : Gap v.dual i j) (n : CrossBound v) :
    Col.Cap (Col.minus v.dual) (f+i-p) := by
  have s := e.flat
  have t := r.flat
  rw [dual_flat] at t
  have w := (measure (f:=Col.flat v) (h:=f) (l:=j) ⟨s,t⟩).2.2.2
  have z := r.diff
  apply cap_cancel e.up (i:=f+i) _ (by omega)
  unfold CrossBound at n
  have a := n.add (weight_peak.cap.mul (e.flat.cap.mul r.flat.cap))
    (j:=f+i) (by omega) (by omega)
  rw [sub_add_cancel] at a
  simpa only [add_neg_cancel_right] using a.add (e.low.mul r.up.cap).neg
    (j:=f+i) le_rfl (by omega)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Resolve
