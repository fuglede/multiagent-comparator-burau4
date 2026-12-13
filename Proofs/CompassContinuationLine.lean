import Proofs.CompassContinuationRay

/-! Heights along a line of levels with constant sign, starting from a cancellation. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

def atLevel (p : Parity.Letter) (d : ℤ) (m : ℕ) : Parity.Letter := (p.1+m*d,p.2)

def line (p : Parity.Letter) (d : ℤ) : ℕ → Walk
  | 0 => []
  | m+1 => atLevel p d m::line p d m

variable {b : Bool} {p q : Parity.Letter} {w : Walk} {s k h j d : ℤ}

theorem first_level (p : Parity.Letter) (d : ℤ) : atLevel p d 0=p := by
  simp [atLevel]

theorem line_disp (p : Parity.Letter) (d : ℤ) (m : ℕ) :
    disp (atLevel p d (m+1)) (atLevel p d m)=power (sign p.2) d := by
  simp [disp,atLevel,add_mul]

theorem Ray.iterate (a : Ray b p q w k h j)
    (l : Parity.orient b (power (sign p.2) d)=Parity.orient b (disp p q)+k-1) (m : ℕ) :
    Ray b (atLevel p d (m+1)) (atLevel p d m) (line p d m++q::w)
      1 (max (j+(m+1)) (h-(m+1))) (j+(m+1)) := by
  induction m with
  | zero =>
    have u := line_disp p d 0
    rw [first_level] at u
    have t : Parity.orient b (bend (atLevel p d 1) p q)=k-1 := by
      rw [bend,u]
      cases b <;> simp [Parity.orient] at l ⊢ <;> omega
    simp only [Nat.cast_zero,zero_add,first_level,line,List.nil_append]
    exact a.next rfl t
  | succ m ih =>
    have t : Parity.orient b (bend (atLevel p d (m+2)) (atLevel p d (m+1))
        (atLevel p d m))=1-1 := by rw [bend,line_disp,line_disp]; simp [Parity.orient]
    have z := ih.next (r:=atLevel p d (m+2)) rfl t
    rw [line,List.cons_append]
    convert z using 1 <;> omega

theorem Ray.profile (a : Ray b p q w k h j) (u : j ≤ h)
    (l : Parity.orient b (power (sign p.2) d)=Parity.orient b (disp p q)+k-1) (m : ℕ) :
    height b (line p d m++q::w)=max (j+m) (h-m) := by
  cases m with
  | zero => simp [line,a.read,max_eq_right u]
  | succ m =>
    rw [line,List.cons_append,Nat.cast_succ]
    exact (a.iterate l m).read

theorem Ray.fall (a : Ray b p q w k h j) (u : j ≤ h)
    (l : Parity.orient b (power (sign p.2) d)=Parity.orient b (disp p q)+k-1) (m : ℕ) :
    height b (line p d (m+1)++q::w)<height b (line p d m++q::w) ↔
      2*(m:ℤ)+2 ≤ h-j := by
  rw [a.profile u l,a.profile u l]; omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
