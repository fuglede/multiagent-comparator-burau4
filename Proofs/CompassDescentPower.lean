import Proofs.CompassDescentClassify

/-! Heights and states for a constant suffix, simultaneously at both ends. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

def powerTail (q : Parity.Letter) (n : ℕ) := List.replicate n q

variable {b : Bool} {p q : Parity.Letter} {n : ℕ}

theorem power_succ (q : Parity.Letter) (n : ℕ) :
    powerTail q (n+1)=q::powerTail q n := List.replicate_succ

theorem plain (q : Parity.Letter) (n : ℕ) :
    point q (powerTail q n) = Col.run (n+1) Gate.origin := by
  induction n with
  | zero => rw [run_succ,run_zero]; exact point_start q
  | succ n ih =>
    rw [power_succ,point_move,ih,run_succ (n+1)]
    simp [changeDir,Crest.flip,disp,power,pivot,change,swap]

theorem start_side (b : Bool) :
    (Parity.side b Gate.origin).x=0 ∧ (Parity.side b Gate.origin).y=0 ∧
    Col.Peak (Parity.side b Gate.origin).c (height b []) := by
  rw [height,(observed_empty _).high_eq]
  cases b
  · exact ⟨rfl,rfl,peak_one⟩
  simp [Parity.side,Gate.origin,Col.dual]; exact peak_T 1

theorem plain_side (b : Bool) (q : Parity.Letter) (n : ℕ) :
    Parity.side b (point q (powerTail q n)) = Col.run (n+1) (Parity.side b Gate.origin) := by
  rw [plain]
  cases b
  · rfl
  exact dual_run _ _

theorem plain_state (b : Bool) (q : Parity.Letter) (n : ℕ) :
    State (Parity.side b (point q (powerTail q n))) (height b [] + n + 1) := by
  obtain ⟨x,y,c⟩ := start_side b
  obtain ⟨u,v⟩ := dominated (v:=Parity.side b Gate.origin) (by rw [y]; exact cap_zero _) c
  have a : State (Col.step (Parity.side b Gate.origin)) (height b []+1) :=
    ⟨u,by rw [show (Col.step _).y=_ from x]; exact cap_zero _,v⟩
  rw [plain_side,Col.run,Function.iterate_succ_apply,add_right_comm]
  exact a.more n



theorem power_height (b : Bool) (q : Parity.Letter) (n : ℕ) :
    height b (powerTail q n)=height b [] + n := by
  cases n with
  | zero => simp [powerTail]
  | succ n =>
    rw [power_succ,Nat.cast_succ,← add_assoc]
    exact (point_height _ _ _).unique (plain_state _ _ _).c

theorem power_holds (q : Parity.Letter) (n : ℕ) : holds q (powerTail q n) := by
  intro b
  rw [← power_succ,power_height,power_height]; omega

theorem power_grows (q : Parity.Letter) (n : ℕ) : Growing (powerTail q n) := by
  rw [← ascent_iff]
  induction n with
  | zero => intro _ _ _ e; simp [powerTail] at e
  | succ n ih =>
    rw [power_succ,ascending_cons]
    exact ⟨power_holds q n,ih⟩

theorem plain_y (b : Bool) (q : Parity.Letter) (n : ℕ) :
    Col.Peak (Parity.side b (point q (powerTail q (n+1)))).y (height b []+n+1) := by
  have t := (plain_state b q n).x
  rw [plain_side] at t ⊢
  rw [run_succ (n+1)]
  exact t
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
