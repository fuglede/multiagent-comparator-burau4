import Proofs.CompassIncidenceGenerator

/-! Five integer statistics and their composition law on words with V = 1. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


open Matrix

structure Stats where
  a : ℤ
  t : ℤ
  p : ℤ
  b : ℤ
  q : ℤ

def crossTerm (s u : Stats) := 3*s.p*u.t - 2*s.a*u.b - 6*s.t*u.p

def combine (s u : Stats) : Stats :=
  ⟨s.a+u.a,s.t+u.t,s.p+u.p,s.b+u.b,s.q+u.q+2*crossTerm s u⟩

def rowSum (A : Mat) (i : Fin 3) := A 1 i + A 2 i

structure First (x : F2) (s : Stats) : Prop where
  unit : V x = 1
  top : D x 0 0 = -s.t - 2*s.b
  mid : D x 1 0 = -2*s.b - 6*s.p
  bot : D x 2 0 = 2*s.b + 3*s.p
  left : rowSum (D x) 1 = -s.a + 2*s.t - 3*s.p
  right : rowSum (D x) 2 = -2*s.a + 2*s.t - 6*s.p

structure Correct (x : F2) (s : Stats) : Prop extends First x s where
  quad : rowSum (Q x) 0 = s.q

variable {x y : F2} {s u : Stats}

theorem First.cross (h : First x s) (g : First y u) :
    rowSum (D x * D y) 0 = crossTerm s u := by
  simp only [rowSum,Matrix.mul_apply,Fin.sum_univ_three,g.top,g.mid,g.bot,h.mid,h.bot,crossTerm]
  have e := h.left
  have f := h.right
  unfold rowSum at e f
  linear_combination (-2*u.b - 6*u.p) * e + (2*u.b + 3*u.p) * f

theorem First.mul (h : First x s) (g : First y u) : First (x*y) (combine s u) := by
  have he (i) : rowSum (D (x*y)) i = rowSum (D x) i + rowSum (D y) i := by
    rw [D_mul,g.unit,h.unit,one_mul,mul_one]
    simp only [rowSum,Matrix.add_apply]
    omega
  constructor
  · rw [V_mul,h.unit,g.unit,one_mul]
  · simp only [D_mul,g.unit,h.unit,one_mul,mul_one,Matrix.add_apply,h.top,g.top,combine]; omega
  · simp only [D_mul,g.unit,h.unit,one_mul,mul_one,Matrix.add_apply,h.mid,g.mid,combine]; omega
  · simp only [D_mul,g.unit,h.unit,one_mul,mul_one,Matrix.add_apply,h.bot,g.bot,combine]; omega
  · rw [he,h.left,g.left]; simp only [combine]; omega
  · rw [he,h.right,g.right]; simp only [combine]; omega

theorem Correct.mul (h : Correct x s) (g : Correct y u) :
    Correct (x*y) (combine s u) := by
  refine ⟨h.toFirst.mul g.toFirst,?_⟩
  rw [Q_mul,g.unit,h.unit,one_mul,mul_one,two_smul]
  simp only [combine,← h.quad,← g.quad,← h.cross g.toFirst,rowSum,Matrix.add_apply]
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
