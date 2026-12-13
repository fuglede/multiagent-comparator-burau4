import Proofs.CompassReturnEquation

/-! A cost bound and the rigid case of equal pairs. The latter forces an alternating prefix. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

variable {d a m t n f : ℤ} {l : List Bool} {s i : Bool}

def budget (a m d t n f : ℤ) :=
  ∃ (i : ℕ) (u b h r : ℤ) (y s : Bool), 0≤u ∧ 0≤b ∧ b≤u+1 ∧ u+b≤ i ∧
    (b=0 → u=i) ∧ (y=true → b>0) ∧
    h=d-2*i-u ∧ residue h s r ∧
    (if u%2=0 then t else -t)= -a ∧
    m+(if u%2=0 then n+(if y then f else 0) else -(n+(if y then f else 0)))=(b+r)*a

theorem Route.budgeted (g : Route a m d t n f l s) : budget a m d t n f := by
  obtain ⟨e,r,h,z⟩ := g.equation
  obtain ⟨t0,b0,bt,tl,k⟩ := statistics (l:=l) (i:=true)
  rw [signs] at e z
  refine ⟨l.length,turns l,blocks true l,d-cost l,r,decide (l.head?=some false),s,
    t0,b0,bt,tl,?_,?_,by omega,h,e,?_⟩
  · intro l0
    have := (empty_blocks l0).2; omega
  · intro hd
    have := of_decide_eq_true hd
    cases l with
    | nil => simp at this
    | cons o l =>
      simp at this
      subst o
      have := (statistics (i:=false) l).2.1
      simp only [blocks,↓reduceIte]; omega
  simpa only [decide_eq_true_eq,adjustment] using z

theorem Route.unit (g : Route 1 m d 1 n 0 l s) :
    turns l%2=1 ∧ ∃ r : ℤ, residue (d-cost l) s r ∧ m-n=blocks true l+r := by
  obtain ⟨e,r,h,z⟩ := g.equation
  rw [signs] at e
  have t : turns l%2≠0 := by intro x; rw [ite_eq_left x] at e; omega
  have a : adjustment l 0=0 := by simp [adjustment]
  rw [a,add_zero,signs,ite_eq_right t,mul_one] at z
  exact ⟨by omega,r,h,by omega⟩

theorem Route.bounds (g : Route 1 m d 1 n 0 l s) :
    5≤d ∧ 0≤m-n ∧ 5*(m-n)≤d+11 := by
  obtain ⟨e,r,h,z⟩ := g.unit
  obtain ⟨u,b,x,y,k⟩ := statistics (i:=true) l
  simp only [↓reduceIte] at x
  unfold residue at h
  omega

theorem Route.equal (g : Route 1 m d 1 m 0 l s) :
    l=List.replicate l.length true ∧ s=true ∧ d=3*l.length+2 ∧ d%6=5 := by
  obtain ⟨e,r,h,z⟩ := g.unit
  obtain ⟨u,b,x,y,k⟩ := statistics (i:=true) l
  unfold residue at h
  obtain ⟨v,p⟩ := empty_blocks (l:=l) (by omega)
  refine ⟨v,?_,by omega,by omega⟩
  rcases h with ⟨_,h|h|h⟩|h
  · omega
  · exact h.1
  · omega
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
