import Lean

/-! The integer support obstruction for a normalized product of five reflection turns. -/

namespace Burau4.FiveGapWidths

/-- When at least two of the three terms can contribute at the outer endpoint. -/
def EndpointTie (a b : Int) : Prop :=
  (a = 0 ∧ b ≤ 0) ∨ (b = 0 ∧ a ≤ 0) ∨ (a = b ∧ 0 ≤ a)

/-- The offset configurations that can lose more than one degree. -/
def DeepCancellation (a b : Int) : Prop :=
  (a = 0 ∧ b = -1) ∨ (b = 0 ∧ a = -1) ∨ (a = b ∧ 0 < a)

/-- The lower bound from one side of a reciprocal diagonal. The offsets are
relative to the corresponding endpoint of the widest term. -/
def EndpointBound (degree base a b : Int) : Prop := by
  classical
  exact DeepCancellation a b ∨
    base + max 0 (max a b) ≤ degree + (if EndpointTie a b then 1 else 0)

private def EndpointCases (degree base a b : Int) : Prop :=
  (a = b ∧ 0 < a) ∨
  (a = 0 ∧ (b = -1 ∨ (b ≤ 0 ∧ base ≤ degree + 1))) ∨
  (b = 0 ∧ (a = -1 ∨ (a ≤ 0 ∧ base ≤ degree + 1))) ∨
  (base ≤ degree ∧ base + a ≤ degree ∧ base + b ≤ degree)

private theorem endpoint_cases {degree base a b : Int}
    (bound : EndpointBound degree base a b) : EndpointCases degree base a b := by
  classical
  unfold EndpointBound at bound
  unfold EndpointCases
  rcases bound with deep | bound
  · unfold DeepCancellation at deep
    omega
  · by_cases tie : EndpointTie a b
    · rw [ite_eq_left tie] at bound
      have base_le : base ≤ degree + 1 := by omega
      unfold EndpointTie at tie
      omega
    · rw [ite_eq_right tie] at bound
      omega

private def MinorCases (degree width a b : Int) : Prop :=
  degree ≤ width ∨
  (0 ≤ a ∧ degree ≤ width + a) ∨
  (0 ≤ b ∧ degree ≤ width + b)

private theorem minor_cases {degree width a b : Int} (opposite : a + b ≤ 0)
    (bound : degree ≤ width + max 0 a + max 0 b) : MinorCases degree width a b := by
  unfold MinorCases
  omega

set_option maxHeartbeats 500000 in
private theorem bounds_inconsistent
  (h0 h1 h2 h3 h4 : Int)
  (l0 l1 l2 l3 l4 : Int)
  (x0 x1 x2 x3 x4 : Int)
  (e0 e1 e2 e3 e4 : Int)
  (boundh0 : 1 ≤ h0)
  (boundh1 : 1 ≤ h1)
  (boundh2 : 1 ≤ h2)
  (boundh3 : 1 ≤ h3)
  (boundh4 : 1 ≤ h4)
  (boundl0 : 1 ≤ l0)
  (boundl1 : 1 ≤ l1)
  (boundl2 : 1 ≤ l2)
  (boundl3 : 1 ≤ l3)
  (boundl4 : 1 ≤ l4)
  (bounde0 : 0 ≤ e0)
  (bounde1 : 0 ≤ e1)
  (bounde2 : 0 ≤ e2)
  (bounde3 : 0 ≤ e3)
  (bounde4 : 0 ≤ e4)
  (balance : x0 + x1 + x2 + x3 + x4 = (h0 + h1 + h2 + h3 + h4) - (l0 + l1 + l2 + l3 + l4))
  (upper0 : EndpointCases e0 (l1 + l2 + l3 + l4 + x3) (x0 - l2) (x1 - l3))
  (lower0 : EndpointCases e0 (h1 + h2 + h3 + h4 - x3) (-x0 - h2) (-x1 - h3))
  (_rank0 : MinorCases (e4 + e0) (h1 + l1 + h2 + l2 + h3 + l3) (x0 - l2) (-x0 - h2))
  (upper1 : EndpointCases e1 (l2 + l3 + l4 + l0 + x4) (x1 - l3) (x2 - l4))
  (lower1 : EndpointCases e1 (h2 + h3 + h4 + h0 - x4) (-x1 - h3) (-x2 - h4))
  (rank1 : MinorCases (e0 + e1) (h2 + l2 + h3 + l3 + h4 + l4) (x1 - l3) (-x1 - h3))
  (upper2 : EndpointCases e2 (l3 + l4 + l0 + l1 + x0) (x2 - l4) (x3 - l0))
  (lower2 : EndpointCases e2 (h3 + h4 + h0 + h1 - x0) (-x2 - h4) (-x3 - h0))
  (rank2 : MinorCases (e1 + e2) (h3 + l3 + h4 + l4 + h0 + l0) (x2 - l4) (-x2 - h4))
  (upper3 : EndpointCases e3 (l4 + l0 + l1 + l2 + x1) (x3 - l0) (x4 - l1))
  (lower3 : EndpointCases e3 (h4 + h0 + h1 + h2 - x1) (-x3 - h0) (-x4 - h1))
  (rank3 : MinorCases (e2 + e3) (h4 + l4 + h0 + l0 + h1 + l1) (x3 - l0) (-x3 - h0))
  (upper4 : EndpointCases e4 (l0 + l1 + l2 + l3 + x2) (x4 - l1) (x0 - l2))
  (lower4 : EndpointCases e4 (h0 + h1 + h2 + h3 - x2) (-x4 - h1) (-x0 - h2))
  (rank4 : MinorCases (e3 + e4) (h0 + l0 + h1 + l1 + h2 + l2) (x4 - l1) (-x4 - h1))
  : False := by
  unfold EndpointCases at *
  unfold MinorCases at *
  grind (splits := 60) (lookahead := false)

/-- Sum in the five cyclic slots. -/
def sumFive (f : Fin 5 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4

/-- Sum over the four slots other than the given one. -/
def otherFour (f : Fin 5 → Int) (i : Fin 5) : Int :=
  f (i + 1) + f (i + 2) + f (i + 3) + f (i + 4)

/-- The cyclic endpoint bounds and rank-one minor bounds for five turns are
inconsistent. Indices in `Fin 5` wrap cyclically. The two signs use the same
diagonal degree by reciprocity. -/
theorem support_impossible (high low phase degree : Fin 5 → Int)
    (high_pos : ∀ i, 1 ≤ high i) (low_pos : ∀ i, 1 ≤ low i)
    (degree_nonneg : ∀ i, 0 ≤ degree i)
    (balance : sumFive phase = sumFive high - sumFive low)
    (upper : ∀ i, EndpointBound (degree i) (otherFour low i + phase (i + 3))
      (phase i - low (i + 2)) (phase (i + 1) - low (i + 3)))
    (lower : ∀ i, EndpointBound (degree i) (otherFour high i - phase (i + 3))
      (-phase i - high (i + 2)) (-phase (i + 1) - high (i + 3)))
    (minor : ∀ i, degree (i + 4) + degree i ≤
      high (i + 1) + low (i + 1) + high (i + 2) + low (i + 2) +
      high (i + 3) + low (i + 3) +
      max 0 (phase i - low (i + 2)) + max 0 (-phase i - high (i + 2))) : False := by
  have minor' (i : Fin 5) := minor_cases
    (show (phase i - low (i + 2)) + (-phase i - high (i + 2)) ≤ 0 by
      have h := high_pos (i + 2)
      have l := low_pos (i + 2)
      omega)
    (minor i)
  have upper' (i : Fin 5) := endpoint_cases (upper i)
  have lower' (i : Fin 5) := endpoint_cases (lower i)
  exact bounds_inconsistent
    (high 0) (high 1) (high 2) (high 3) (high 4)
    (low 0) (low 1) (low 2) (low 3) (low 4)
    (phase 0) (phase 1) (phase 2) (phase 3) (phase 4)
    (degree 0) (degree 1) (degree 2) (degree 3) (degree 4)
    (high_pos 0) (high_pos 1) (high_pos 2) (high_pos 3) (high_pos 4)
    (low_pos 0) (low_pos 1) (low_pos 2) (low_pos 3) (low_pos 4)
    (degree_nonneg 0) (degree_nonneg 1) (degree_nonneg 2) (degree_nonneg 3) (degree_nonneg 4) balance
    (upper' 0) (lower' 0) (minor' 0)
    (upper' 1) (lower' 1) (minor' 1)
    (upper' 2) (lower' 2) (minor' 2)
    (upper' 3) (lower' 3) (minor' 3)
    (upper' 4) (lower' 4) (minor' 4)

end Burau4.FiveGapWidths
