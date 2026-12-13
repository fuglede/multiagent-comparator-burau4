import Proofs.CompassTriples

/-! A quadratic equation controls simultaneous growth of a P and a Q
run. The variable is (-X³)^k even though both runs gain 3k letters. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def together (l r : List Bool) (k : ℕ) :=
  List.replicate (3*k) true ++ (l ++ (List.replicate (3*k) false ++ r))

theorem together_data (l r : List Bool) (k : ℕ) :
    (together l r k).length = (l++r).length + 6*k ∧
    (Closed (together l r k) ↔ Closed (l++r)) ∧
    high (together l r k) = high (l++r) + 3*k := by
  simp [together,Closed,high,List.count_replicate]
  omega

def top (l r : List Bool) := (planePart * pencil l * qLine * pencil r).trace
def bottom (l r : List Bool) := (projector * pencil l * qPlane * pencil r).trace
def centerTerm (l r : List Bool) : ℤ[X] :=
  disc^2 * X^high (l++r) - (planePart * pencil l * qPlane * pencil r).trace -
    (projector * pencil l * qLine * pencil r).trace

theorem together_trace (l r : List Bool) (k : ℕ) :
    ((-1 : ℤ[X])^k * disc^2) * (pencil (together l r k)).trace =
      bottom l r + tripleScale k * (planePart * pencil l * qPlane * pencil r).trace +
      tripleScale k * (projector * pencil l * qLine * pencil r).trace +
      (tripleScale k)^2 * top l r := by
  have he : ((-1 : ℤ[X])^k * disc^2) • pencil (together l r k) =
      (((-1 : ℤ[X])^k * disc) • pencil (List.replicate (3*k) true)) * pencil l *
      (disc • pencil (List.replicate (3*k) false)) * pencil r := by
    rw [together,pencil_append,pencil_append,pencil_append,pow_two,← mul_assoc,mul_smul]
    simp only [smul_mul_assoc,mul_smul_comm,mul_assoc]
    exact smul_comm _ _ _
  rw [← smul_eq_mul,← Matrix.trace_smul,he,p_triples,q_triples]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,
    smul_eq_mul]
  unfold bottom top
  ring

def Root (A B H : ℤ[X]) (k : ℕ) : Prop :=
  A * (tripleScale k)^2 + B = H * tripleScale k

theorem together_iff {l r : List Bool} (hc : Closed (l++r))
    (ho : (l++r).length % 2 = 1) (k : ℕ) :
    Square (together l r k) ↔ Root (top l r) (bottom l r) (centerTerm l r) k := by
  obtain ⟨hl,hh,hd⟩ := together_data l r k
  have h := hh.mpr hc
  have he : (together l r k).length % 2 = 1 := by omega
  have ht : (X : ℤ[X])^(3*k) * (-1)^k = tripleScale k := by
    rw [tripleScale,pow_mul,← mul_pow,mul_neg_one]
  have hn := mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr (one_ne_zero (α := ℤ[X]))))
    (pow_ne_zero 2 disc_ne)
  rw [show Square (together l r k) ↔ (pencil (together l r k)).trace =
      X^high (together l r k) from
      ⟨fun hs => (trace_iff h he).mpr hs.eq,fun e => ⟨h,by omega,(trace_iff h he).mp e⟩⟩,
    ← mul_right_inj' hn,together_trace,hd,pow_add,Root,centerTerm]
  constructor <;> intro e
  · linear_combination e + disc^2 * X^high (l++r) * ht
  · linear_combination e - disc^2 * X^high (l++r) * ht

end
end Burau4.Compass
