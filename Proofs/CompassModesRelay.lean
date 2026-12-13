import Proofs.CompassModesJumps

/-! A length-independent induction with one remembered level displacement. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {v : Col} {f g p h k i j a b : ℤ}

def Relay (k : ℤ) (v : Col) := (k= -2 ∨ Safe v) ∧ (k=2 ∨ Active v)

theorem Full.relay (e : Full v) (k : ℤ) : Relay k v :=
  ⟨.inr e.safe,.inr e.active⟩

theorem Relay.bounds (e : Relay k v) : ∃ i j, Bounds v i j := by
  rcases e.1 with h|r
  · rcases e.2 with t|⟨_,_,_,_,q,u⟩
    · omega
    exact q.bounds u
  obtain ⟨_,q⟩ := r.reg
  exact ⟨_,_,regular_bounds q⟩

theorem Relay.advance {n : ℕ} (e : Relay h v) (l : 4≤n) (m : 4 ∣ n)
    (d : Bool) (s : |k|=2 ∨ 4≤|k|)
    (turn : |k|=2 → |h|=2 → k=if d then h else -h) :
    Relay k (Col.run n (pivot d k v)) := by
  obtain ⟨i,j,r⟩ := e.bounds
  rcases s with a|a
  · specialize turn a
    rw [abs_eq_max_neg] at a turn
    rcases show k=2 ∨ k= -2 by omega with rfl|rfl <;> cases d <;> simp only [Bool.false_eq_true,
      ite_false,ite_true] at turn
    · exact ⟨.inr (r.close l),.inl rfl⟩
    · have z := e.1.resolve_left (by omega)
      exact (z.right l m).relay _
    · have z := e.1.resolve_left (by omega)
      exact (z.left l m).relay _
    have z := e.2.resolve_left (by omega)
    exact ⟨.inl rfl,.inr (z.switch l m)⟩
  exact (r.far a d l m).relay _

theorem turn_power (i j r k l : ℤ) (turn : |i-j|=2 → |j-r|=2 → i=r)
    (a : |power k (i-j)|=2) (b : |power l (j-r)|=2) :
    power k (i-j) = if Crest.flip l k then power l (j-r) else -power l (j-r) := by
  rw [abs_power] at a b
  rw [turn a b]
  by_cases x : k<0 <;> by_cases y : l<0 <;> simp [power,Crest.flip,x,y]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
