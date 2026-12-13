import Proofs.CompassContinuationLine

/-! A false branch of prescribed length. Its height profile is exact on both sides of the minimum. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

variable {b : Bool} {p q : Parity.Letter} {n : ℕ}

theorem power_ray (s : p.2=q.2) (k : Parity.orient b (disp p q)=1) (l : 2≤n) :
    Ray b p q (powerTail q n) 0 (height b []+n+1) (height b []+1) := by
  obtain ⟨i,j,t⟩ := (power_unit b q n).ordered
  have x := (Descent.delayed ((power_fall s).mpr ⟨k,l⟩).le).1
  rw [straight_input s] at x
  have z := LocalShape.start t s (t.align x).symm
  have g : Col.Peak (errorAt b p q (powerTail q n)) (height b []+1) := by
    rw [errorAt,straight_input s,k,c_point]
    exact plain_aux _ _ _
  rw [z.e.peak.unique g,← power_succ,power_height,Nat.cast_succ,← add_assoc] at z
  exact z

theorem line_zero (p : Parity.Letter) (m : ℕ) : line p 0 m=powerTail p m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [line,ih,power_succ]; simp [atLevel]

theorem power_profile (s : p.2=q.2) (k : Parity.orient b (disp p q)=1) (l : 2≤n) (m : ℕ) :
    height b (powerTail p m++q::powerTail q n) = height b []+1+max (m:ℤ) (n-m) := by
  have d : Parity.orient b (power (sign p.2) 0)=Parity.orient b (disp p q)+0-1 := by
    rw [k]; simp [Parity.orient,power]
  rw [← line_zero,(power_ray s k l).profile (by omega) d]
  omega

theorem valley (s : p.2=q.2) (k : Parity.orient b (disp p q)=1) (l : 2≤n) (m : ℕ) :
    height b (powerTail p (m+1)++q::powerTail q n) <
        height b (powerTail p m++q::powerTail q n) ↔ 2*m+2≤n := by
  rw [power_profile s k l,power_profile s k l]
  omega



theorem arbitrarily_long (b : Bool) (q : Parity.Letter) (m : ℕ) (u : 0<m) :
    ∃ p : Parity.Letter, p.2=q.2 ∧
      (∀ i : ℕ, height b (powerTail p (i+1)++q::powerTail q (2*m)) <
        height b (powerTail p i++q::powerTail q (2*m)) ↔ i<m) ∧
      (∀ w, succeeds b (Parity.opposite p::w)=true →
        output (Y (q::powerTail q (2*m)))≠output (Y (Parity.opposite p::w))) := by
  obtain ⟨p,s,k⟩ := shift_exists b q 1
  refine ⟨p,s,fun i => ?_,fun w a e => ?_⟩
  · rw [valley s k (by omega)]; omega
  rw [← power_succ] at e
  have t := power_unique a e
  rw [power_succ] at t
  have z := congrArg Prod.snd (List.cons.inj t).1
  simp [Parity.opposite,s] at z
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
