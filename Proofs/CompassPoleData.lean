import Proofs.CompassPoleOrbit

/-! Six integer readings at the sign specialization, with the composition law. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


structure Data where
  e : ℤ
  a : ℤ
  u : ℤ
  c : ℤ
  p : ℤ
  q : ℤ

def join (s t : Data) : Data :=
  ⟨s.e*t.e,s.a*t.e+s.e*t.a,s.u+s.e*t.u,s.c*t.e+t.c,
    s.p*t.e+2*s.u*t.c+s.e*t.p,s.q*t.e+2*s.c*t.a+t.q⟩

def block (n d e r : ℤ) : Data :=
  ⟨e,-r*e,2*(n+d)*(e-1),-n*(1-e),-4*(e-1)*n*(n+d),-n*(1-e+2*r*e)⟩

def datum (i k : ℤ) := block (i/2) (i%2) (parity k) (rate i k)

structure Reads (x : F2) (s : Data) : Prop where
  base : valueN x = axis0 s.e
  top : linear x 0 0 = s.a
  right : linear x 1 2 = s.u
  bot : linear x 2 0 = s.c
  mid : linear x 1 0 = 0
  last : linear x 2 2 = 0
  row : linear x 0 1 = 0
  fst : quad x 1 0 = s.p
  snd : quad x 2 0 = s.q

theorem reads_gen (i k : ℤ) : Reads (generator i k) (datum i k) := by
  refine ⟨gen_base i k,?_,?_,?_,?_,?_,?_,(gen_quad i k).1,(gen_quad i k).2⟩ <;>
    rw [gen_linear] <;> rfl

theorem Reads.mul {x y : F2} {s t : Data} (h : Reads x s) (g : Reads y t) :
    Reads (x*y) (join s t) := by
  constructor
  · rw [value_mulN,h.base,g.base]
    simp [axis0,join]
  all_goals
    simp [linear_mul,quad_mul,two_smul,h.base,g.base,axis0,join,Matrix.mul_apply,Matrix.vecMul,
      dotProduct,Fin.sum_univ_three,h.top,g.top,h.right,g.right,h.bot,g.bot,h.mid,g.mid,h.last,g.last,
      h.row,g.row,h.fst,g.fst,h.snd,g.snd]
  all_goals ring

def viable (s : Data) : Prop := s.c = 0 ∧ EqualSize s.p s.q

theorem Reads.check {x : F2} {s : Data} (h : Reads x s) (a : accepts (vec x)) : viable s := by
  have b (i : Fin 3) : alt 0 (X x i 0) = axis0 s.e i 0 :=
    congrArg (fun M : Mat => M i 0) h.base
  have e := (test a).low (b 1) (b 2)
  change EqualSize (linear x 1 0) (linear x 2 0) at e
  rw [h.mid,EqualSize] at e
  have hc : linear x 2 0 = 0 := by omega
  rw [viable,← h.bot,← h.fst,← h.snd]
  exact ⟨hc,(test a).next (b 1) (b 2) h.mid hc⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
