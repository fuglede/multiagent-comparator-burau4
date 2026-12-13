import Proofs.CompassMiddleOptions

/-! Two mutually reflected commutators realize the two possibilities. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

open Gate
variable {x y : F2} {p q : R}

def otherSeed : F2 := crossGen*(axisGen⁻¹*crossGen⁻¹)*axisGen

theorem other_closed : closed otherSeed := by
  simp [closed,otherSeed,map_mul,map_inv,exchange_a,exchange_b,indexB]

theorem seed_turn : atTurn seed := by
  rw [atTurn,seed,← zpow_neg_one axisGen,observable_right,← zpow_neg_one crossGen,observable_left]

theorem other_tail : tailCol otherSeed=(tailCol seed).swap := by
  have t : (tailCol crossGen⁻¹).swap=tailCol crossGen := by
    simpa [tail_one,show origin.swap=origin from rfl,last_pos] using
      (last_neg 1).trans (show Col.step (tailCol 1).swap=tailCol (crossGen*1) by
        rw [last_pos,tail_one]; rfl)
  rw [otherSeed,seed,← zpow_neg_one axisGen,tail_right,← zpow_one axisGen,tail_right,
      last_neg,last_pos,zpow_one,← zpow_one axisGen,last_axis,zpow_one]
  rw [last_axis,t]
  simp [change,swap]

theorem other_turn : atTurn otherSeed := by
  change Col.flat (tailCol otherSeed)=_
  rw [other_tail,flat_swap]
  exact seed_turn

theorem Turn.swap (h : Turn seed p q) : Turn otherSeed q p := by
  refine ⟨index_zero.mp other_closed.1,other_turn,?_,?_,h.b,h.a⟩
  · rw [other_tail,plus_swap,h.down,← mul_assoc,Col.unit_T,one_mul]
  rw [other_tail,minus_swap,h.up]

theorem Turn.read (a : Turn x p q) (b : Turn y p q) (u : closed x) (v : closed y) :
    X x=X y := by
  obtain ⟨c,t⟩ := tag a.base (by rw [show observable x=_ from a.scalar]; exact sharp)
  have s : Tagged y c := by
    unfold Tagged
    rw [b.base,show observable y=observable x from b.scalar.trans a.scalar.symm,
      b.up,b.down,← a.up,← a.down]
    exact ⟨rfl,t.2⟩
  exact HasCode.closed_read (c:=c) ⟨0,by simpa using t⟩ ⟨0,by simpa using s⟩ u v

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
