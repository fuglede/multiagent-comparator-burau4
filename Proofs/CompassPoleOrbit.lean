import Proofs.CompassPoleSecond

/-! The first surviving orders of the two lower entries must match up to sign. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def EqualSize (x y : ℤ) := x=y ∨ x= -y

theorem EqualSize.flip {x y : ℤ} (h : EqualSize x y) : EqualSize x (-y) := by
  unfold EqualSize at *; omega

theorem EqualSize.scale {x y : ℤ} (h : EqualSize x y) (i : ℤ) : EqualSize (parity i*x) y := by
  rcases signs i with he|he <;> rw [he] <;> unfold EqualSize at * <;> omega

structure Test (p : Coord) : Prop where
  zero : EqualSize (alt 0 p.1) (alt 0 p.2)
  low : alt 0 p.1 = 0 → alt 0 p.2 = 0 → EqualSize (alt 1 p.1) (alt 1 p.2)
  next : alt 0 p.1 = 0 → alt 0 p.2 = 0 → alt 1 p.1 = 0 → alt 1 p.2 = 0 →
    EqualSize (alt 2 p.1) (alt 2 p.2)

theorem Test.move {p : Coord} (h : Test p) (i : ℤ) : Test (turn i p) := by
  constructor <;> simp only [turn,(alt_mul _ _).1,(alt_mul _ _).2.1,(alt_mul _ _).2.2,alt_T,pow_zero,
    mul_one]
  · exact h.zero.scale i
  · intro a b
    have e : alt 0 p.1 = 0 := (mul_eq_zero.mp a).resolve_left (by rcases signs i with e|e <;> omega)
    rw [e,mul_zero,zero_add]
    exact (h.low e b).scale i
  · intro a b u v
    have ne : parity i ≠ 0 := by rcases signs i with e|e <;> omega
    have e := (mul_eq_zero.mp a).resolve_left ne
    rw [e,mul_zero,zero_add] at u
    have f := (mul_eq_zero.mp u).resolve_left ne
    rw [e,f,mul_zero,mul_zero,zero_add,zero_add]
    exact (h.next e b f v).scale i

theorem Test.reflect {p : Coord} (h : Test p) : Test (mirror p) := by
  have hp : alt 0 P = -1 := by simp [P,Sides.S,alt_T,parity,alt_one]
  have hb : alt 0 (B 0) = 0 := by simp [B,(alt_mul _ _).1,alt_T,alt_one,parity]
  have hc : alt 0 (C' 0) = 0 := by simp [C',alt_T,alt_one,parity]
  constructor <;> simp only [mirror,map_add,(alt_mul _ _).1,(alt_mul _ _).2.1,(alt_mul _ _).2.2,
    map_neg,hp,hb,hc,neg_neg,neg_mul,one_mul,zero_mul,zero_add,add_zero,neg_eq_zero]
  · exact h.zero.flip
  · intro a b
    simpa [a,b] using (h.low a b).flip
  · intro a b u v
    simp [a,b] at u v
    simpa [a,b,u,v] using (h.next a b u v).flip

theorem test {p : Coord} (e : accepts p) : Test p := by
  have h := (accepts_iff p).mp e
  clear e
  induction h with
  | @start q h =>
    have he : q.1 = -q.2 := eq_neg_of_add_eq_zero_left h
    constructor <;> simp [he,EqualSize]
  | move i _ ih => exact ih.move i
  | flip _ ih => exact ih.reflect

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
