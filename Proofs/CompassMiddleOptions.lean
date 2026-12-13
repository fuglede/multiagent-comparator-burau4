import Proofs.CompassMiddleTurn

/-! The derivative at minus one removes the reversed trinomial for the chosen turn. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate Pole
variable {x : F2} {f p q : R}

theorem shift_mom (i : ℤ) (e : mom 0 f=1) (t : mom 1 f=2) : mom 1 (T i*f)=i+2 := by
  rw [(moments_mul _ _).2,e,t,mom_t,mom_t,pow_zero,pow_one,mul_one,one_mul]

theorem turn_unit (a : Translate f 1) (e : mom 0 f=1) (t : mom 1 f=2) : f=T 2 := by
  apply unit_formula (x:=f) ⟨invert f,a.unit.symm⟩ e |>.trans
  rw [t]

theorem turn_tri (a : sq f=sq tri) (e : mom 0 f=1) (t : mom 1 f=2) (u : alt 1 f= -2) :
    f=T (-3)*tri := by
  obtain ⟨d,i,h⟩ := tri_shapes a e
  have v := shift_mom i e t
  rw [h] at v
  cases d
  · change T i*f=tri at h
    change mom 1 tri=_ at v
    norm_num [tri,mom_t,m_one] at v
    rw [show i=3 by omega] at h
    rw [← h,← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul]
  have z : model 3 tri true= -T 3+T 1+1 := by
    change reverse 3 tri=_
    simp only [reverse,tri,map_add,map_neg,map_one,invert_T,mul_add,mul_neg,mul_one,← T_add]
    norm_num
  rw [z] at v h
  norm_num [mom_t,m_one] at v
  rw [show i= -4 by omega] at h
  have w : alt 0 f=1 := by
    have r := congrArg (alt 0) h
    norm_num [(alt_mul _ _).1,alt_T,alt_one,Pole.parity] at r
    omega
  have r := congrArg (alt 1) h
  norm_num [(alt_mul _ _).2.1,alt_T,alt_one,Pole.parity,w,u] at r

def longer : R := T (-3)*tri

theorem Turn.options (h : Turn x p q) :
    (p=T 2 ∧ q=longer) ∨ (p=longer ∧ q=T 2) := by
  obtain ⟨u,v⟩ := h.derivatives
  have s := h.alternating
  have t : alt 1 (T 2)=2 := by rw [alt_T]; decide
  rcases divide_energy h.a h.b h.pair with ⟨a,b⟩|⟨a,b⟩
  · have z := turn_unit a h.a u
    rw [z,t] at s
    exact .inl ⟨z,turn_tri b h.b v (by omega)⟩
  have z := turn_unit b h.b v
  rw [z,t] at s
  exact .inr ⟨turn_tri a h.a u (by omega),z⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
