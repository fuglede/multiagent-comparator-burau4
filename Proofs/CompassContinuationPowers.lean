import Proofs.CompassContinuationGuard

/-! Sharpness and exact levels of the two second descents for powers. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {n : ℕ}

theorem power_unit (b : Bool) (q : Parity.Letter) (n : ℕ) :
    uniform b (q::powerTail q n) := by
  rw [← power_succ,uniform_iff,Excess.gain,power_height]
  exact ⟨power_climbs _ _ _,by simp [powerTail]⟩

theorem same_level (s : r.2=p.2) (k : Parity.orient b (disp p q)=1) :
    Parity.orient b (bend r p q)= -1 ↔ r=p := by
  simp only [Parity.orient,bend,disp,power,s] at k ⊢
  constructor
  · intro l
    exact Prod.ext (by split_ifs at k l <;> omega) s
  rintro rfl
  split_ifs at k ⊢ <;> omega

theorem other_level (u : r.2≠p.2) (s : p.2=q.2) (k : Parity.orient b (disp p q)=1) :
    Parity.orient b (disp r p)=1 ↔ r=Parity.opposite q := by
  have t : r.2=(!q.2) := by rw [s] at u; cases i : q.2 <;> simp [i] at u ⊢ <;> exact u
  have m : sign r.2= -sign p.2 := by rw [t,s]; cases q.2 <;> rfl
  have z : power (sign r.2) (r.1-p.1) = power (sign p.2) (p.1-r.1) := by
    rw [m]; cases p.2 <;> simp [power,sign]
  simp only [Parity.orient,disp,z] at k ⊢
  simp only [power] at k ⊢
  constructor
  · intro l
    exact Prod.ext (by change r.1=q.1; split_ifs at k l <;> omega) t
  intro l
  have j : r.1=q.1 := by rw [l]; rfl
  rwa [j]



theorem power_options (s : p.2=q.2) (k : Parity.orient b (disp p q)=1) :
    options b r p q (powerTail q n) ↔
      (r=p ∧ 4≤n) ∨ (r=Parity.opposite q ∧ 5≤n) := by
  have t : (Parity.opposite q).2≠p.2 := by rw [s]; simp [Parity.opposite]
  rw [options,depth,depth,errorAt,power_match s (by decide),power_match s (by decide)]
  constructor
  · rintro (⟨u,l,_,g⟩|⟨u,l,_,g⟩)
    · exact .inl ⟨(same_level u k).mp l,by omega⟩
    exact .inr ⟨(other_level u s k).mp l,by omega⟩
  rintro (⟨rfl,g⟩|⟨rfl,g⟩)
  · exact .inl ⟨rfl,(same_level rfl k).mpr rfl,k,by omega⟩
  exact .inr ⟨t,(other_level t s k).mpr rfl,k,by omega⟩

theorem power_second (s : p.2=q.2) (k : Parity.orient b (disp p q)=1) (l : 2≤n) :
    FreeGroup.IsReduced (r::p::q::powerTail q n) ∧
      height b (r::p::q::powerTail q n)<height b (p::q::powerTail q n) ↔
      (r=p ∧ 4≤n) ∨ (r=Parity.opposite q ∧ 5≤n) := by
  have a := power_unit b q n
  obtain ⟨i,j,t⟩ := a.ordered
  have f := (power_fall s).mpr ⟨k,l⟩
  rw [← power_options s k]
  constructor
  · rintro ⟨red,h⟩
    exact (LocalShape.classify t red a.higher f).mp h
  intro o
  have red : FreeGroup.IsReduced (r::p::q::powerTail q n) := by
    refine FreeGroup.isReduced_cons_cons.mpr ⟨?_,
      FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => s,succeeds_reduced a.success⟩⟩
    intro e
    rcases (power_options s k).mp o with ⟨rfl,_⟩|⟨rfl,_⟩
    · rfl
    change q.1=p.1 at e
    simp [Parity.orient,disp,power,e] at k
  exact ⟨red,(LocalShape.classify t red a.higher f).mpr o⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
