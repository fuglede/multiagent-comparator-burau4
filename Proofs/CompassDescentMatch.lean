import Proofs.CompassDescentDefect

/-! Exact depth of the cancellation for the first change of level after a power. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {p q : Parity.Letter} {n : ℕ} {k : ℤ}

theorem straight_input (s : p.2=q.2) (b : Bool) (w : Walk) :
    (incoming b p q w).y=T (Parity.orient b (disp p q))*(Parity.side b (point q w)).y := by
  rw [incoming,show changeDir p q=false by simp [changeDir,s,Crest.flip]]
  rfl

theorem power_match (s : p.2=q.2) (a : 0<k) :
    Col.Cap ((incoming b p q (powerTail q n)).y + observed b (q::powerTail q n))
      (height b (q::powerTail q n)-k) ↔
      Parity.orient b (disp p q)=1 ∧ k≤n := by
  rw [straight_input s,c_point]
  have z := plain_state b q n
  have t := (point_height b q (powerTail q n)).unique z.c
  rw [t]
  have f := plain_aux b q n
  dsimp only at f
  constructor
  · intro l
    have d : Parity.orient b (disp p q)=1 := by
      cases n with
      | zero =>
        have e : (Parity.side b (point q (powerTail q 0))).y=0 := by
          rw [plain_side,run_succ,run_zero]
          exact (start_side b).1
        rw [e,mul_zero,zero_add] at l
        have := z.c.le l; omega
      | succ n =>
        have g := (plain_y b q n).shift (Parity.orient b (disp p q))
        rcases lt_trichotomy (Parity.orient b (disp p q)) 1 with h|h|h
        · have := (z.c.after g.cap (by omega)).le l; omega
        · exact h
        have := (g.add z.c.cap (by omega)).le l; omega
    rw [d] at l
    exact ⟨d,by have := f.le l; omega⟩
  rintro ⟨d,h⟩
  rw [d]
  exact f.cap.mono (by omega)



theorem power_fall (s : p.2=q.2) :
    height b (p::q::powerTail q n)<height b (q::powerTail q n) ↔
      Parity.orient b (disp p q)=1 ∧ 2≤n := by
  rw [drop_iff,power_match s (by decide)]
  omega

theorem power_bridge {r : Parity.Letter} (t : r.2=p.2) (s : p.2=q.2) :
    Bridge r p q (powerTail q n) ↔ r=p ∧ |p.1-q.1|=1 ∧ 3≤n := by
  have a : ∀ i, FreeGroup.IsReduced (q::powerTail q i) := by
    intro i
    induction i with
    | zero => simp [powerTail]
    | succ i ih =>
      rw [power_succ]; exact FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl,ih⟩
  have d : FreeGroup.IsReduced (p::q::powerTail q n) := FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => s,a n⟩
  have e : FreeGroup.IsReduced (r::p::q::powerTail q n) := FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => t,d⟩
  rw [bridge_iff e (power_holds q n),and_iff_right t,and_iff_right s]
  simp only [triple,power_match s (show (0:ℤ)<3 by decide)]
  constructor
  · rintro ⟨b,h,g,l⟩
    simp only [bend,Parity.orient,disp,t,power] at h g
    rw [abs_eq_max_neg]
    refine ⟨Prod.ext ?_ t,?_⟩ <;> split_ifs at h g <;> omega
  rintro ⟨rfl,h,l⟩
  rw [abs_eq_max_neg] at h
  have u : disp r r=0 := by simp [disp,power]
  have z : |disp r q|=1 := by simp [disp,power,abs_eq_max_neg]; split <;> omega
  obtain ⟨b,g⟩ : ∃ b, Parity.orient b (disp r q)=1 := by
    rw [abs_eq_max_neg] at z
    by_cases v : disp r q=1
    · exact ⟨false,v⟩
    exact ⟨true,show -disp r q=1 by omega⟩
  refine ⟨b,?_,g,by omega⟩
  rw [bend,u,zero_sub]
  cases b <;> simp [Parity.orient] at * <;> omega


theorem power_bridge_iff {r : Parity.Letter} :
    Bridge r p q (powerTail q n) ↔
      r=p ∧ p.2=q.2 ∧ |p.1-q.1|=1 ∧ 3≤n := by
  constructor
  · intro a
    obtain ⟨e,g,h⟩ := (power_bridge a.like.1 a.like.2).mp a
    exact ⟨e,a.like.2,g,h⟩
  rintro ⟨rfl,s,t,u⟩
  exact (power_bridge rfl s).mpr ⟨rfl,t,u⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
