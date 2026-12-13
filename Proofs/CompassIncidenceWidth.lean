import Proofs.CompassIncidenceNormal

/-! The simultaneous highest and lowest exponents give a strictly decreasing orbit algorithm. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


def high (f : R) := f.degree.unbotD 0
def width (f : R) := high f + high (invert f)
def offset (p : Coord) := high p.1 - high p.2
def mass (p : Coord) := (width p.2).toNat

theorem measure {f : R} {h l : ℤ} (e : Ends f h l) :
    high f = h ∧ width f = h+l ∧ f ≠ 0 ∧ 0 ≤ h+l := by
  have hn : f ≠ 0 := by
    intro hz
    have := e.hi
    simp [hz] at this
  obtain ⟨i,j,a,b⟩ := finite_ends hn
  have h₀ := WithBot.coe_injective (a.hi.symm.trans e.hi)
  have h₁ := WithBot.coe_injective (a.lo.symm.trans e.lo)
  exact ⟨by simp [high,e.hi],by simp [high,width,e.hi,e.lo],hn,by omega⟩

theorem ends_reflection : Ends (-P) 1 1 ∧ Ends (B 0) 1 2 ∧
    Ends (C' 0) 1 0 ∧ Ends P 1 1 := by
  have s : Ends Sides.S 1 1 :=
    ((ends_T 1).neg.add (ends_T (-1)).neg (by decide) (by decide))
  have p : Ends P 1 1 := by
    rw [P,sub_eq_add_neg]
    exact ends_one.add s.neg (by decide) (by decide)
  refine ⟨p.neg,?_,?_,p⟩
  · rw [B,T_zero,one_mul]
    exact s.mul (ends_one.add (ends_T (-1)) (by decide) (by decide))
  · rw [C',neg_zero,T_zero,mul_one]
    exact ends_one.add (ends_T 1) (by decide) (by decide)

structure EndsPair (p : Coord) (h l d : ℤ) : Prop where
  fst : Ends p.1 h (l+d)
  snd : Ends p.2 h l

theorem EndsPair.step {p : Coord} {h l d i : ℤ} (a : EndsPair p h l d)
    (hi : i ≠ 0) (hd : i ≠ d-1) :
    EndsPair (mirror (turn i p)) (h+1+max i 0) (l+1+max (d-1-i) 0) 1 := by
  obtain ⟨r,b,c,e⟩ := ends_reflection
  have u := (ends_T i).mul a.fst
  constructor
  · change Ends (-P*(T i*p.1)+B 0*p.2) _ _
    convert (r.mul u).add (b.mul a.snd) (by omega) (by omega) using 1 <;> omega
  · change Ends (C' 0*(T i*p.1)+P*p.2) _ _
    convert (c.mul u).add (e.mul a.snd) (by omega) (by omega) using 1 <;> omega



theorem built_ends {p : Coord} (b : Built p) :
    ∃ h l d, EndsPair p h l d ∧ (d=1 ∨ (d=0 ∧ onLine p)) := by
  induction b with
  | @start q hn e =>
    have he : q.1 = -q.2 := eq_neg_of_add_eq_zero_left e
    have hu : q.2 ≠ 0 := by
      intro h
      exact hn (Prod.ext (by rw [he,h,neg_zero]; rfl) h)
    obtain ⟨i,j,h,_⟩ := finite_ends hu
    exact ⟨i,j,0,⟨by rw [he,add_zero]; exact h.neg,h⟩,.inr ⟨rfl,e⟩⟩
  | step _ i hi hs ih =>
    obtain ⟨h,l,d,a,hd⟩ := ih
    have he : i ≠ d-1 := by rcases hd with hd|⟨hd,hp⟩ <;> simp_all
    exact ⟨_,_,1,a.step hi he,.inl rfl⟩

theorem measure_turn {p : Coord} {h l d : ℤ} (a : EndsPair p h l d) (i : ℤ) :
    offset (turn i p) = i ∧ width (turn i p).1 = width (turn i p).2 + d ∧
    (turn i p).1 ≠ 0 ∧ (turn i p).2 ≠ 0 := by
  obtain ⟨u,v,b,_⟩ := measure ((ends_T i).mul a.fst)
  obtain ⟨e,f,c,_⟩ := measure a.snd
  exact ⟨by simp only [offset,turn,u,e]; omega,by simp only [turn,v,f]; omega,b,c⟩

theorem Built.grow {p : Coord} (b : Built p) {i : ℤ} (hi : i ≠ 0)
    (hs : i ≠ -1 ∨ ¬ onLine p) :
    mass (turn i p) + 3 ≤ mass (mirror (turn i p)) := by
  obtain ⟨h,l,d,a,hd⟩ := built_ends b
  have he : i ≠ d-1 := by rcases hd with hd|⟨hd,hp⟩ <;> simp_all
  obtain ⟨_,u,_,e⟩ := measure a.snd
  obtain ⟨_,v,_,f⟩ := measure (a.step hi he).snd
  unfold mass
  rw [v,show (turn i p).2=p.2 from rfl,u]
  omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
