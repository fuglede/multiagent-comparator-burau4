import Proofs.CompassModesJumps

/-! A length-independent induction with one remembered level displacement. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {q t : Modulus} {v : Col} {f g p h k i j a b : ℤ}

def Relay (q : Modulus) (k : ℤ) (v : Col) := (k= -2 ∨ Safe v) ∧ (k=2 ∨ Active q v)

theorem Full.relay (e : Full q v) (k : ℤ) : Relay q k v :=
  ⟨.inr e.safe,.inr e.active⟩

theorem Relay.bounds (e : Relay q k v) : ∃ i j, Bounds v i j := by
  rcases e.1 with h|r
  · rcases e.2 with t|⟨_,_,_,_,q,u⟩
    · omega
    exact q.bounds u
  obtain ⟨_,q⟩ := r.reg
  exact ⟨_,_,regular_bounds q⟩

theorem Relay.advance {n : ℕ} (e : Relay t h v) (l : 4≤n) (m : q.val ∣ (n:ℤ))
    (d : Bool) (s : |k|=2 ∨ 3≤|k|) (same : |k|=2 → q=t)
    (turn : |k|=2 → |h|=2 → k=if d then h else -h) :
    Relay q k (Col.run n (pivot d k v)) := by
  obtain ⟨i,j,r⟩ := e.bounds
  rcases s with a|a
  · obtain rfl := same a
    specialize turn a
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
