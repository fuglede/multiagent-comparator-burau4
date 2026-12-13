import Proofs.CompassContinuationExit

/-! The first run of any strictly rising rival must end early enough to change signs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder
noncomputable section

def initial (d : Bool) : Walk → ℕ
  | [] => 0
  | p::w => if p.2=d then initial d w+1 else 0

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {s k h j : ℤ}

theorem Ray.must_turn (a : Ray b p q w k h j)
    (red : FreeGroup.IsReduced (p::q::w))
    (d : height b (p::q::w)<height b (q::w))
    (c : succeeds b v=true) (e : output (Y (p::q::w))=output (Y v)) :
    initial (!p.2) v < v.length ∧ 2*(initial (!p.2) v : ℤ)+5 ≤ h-j := by
  induction v generalizing p q w k h j with
  | nil => exact (a.no_end e).elim
  | cons r v ih =>
    have f : height b (Parity.opposite r::p::q::w)<height b (p::q::w) := by
      rw [rival_height e,same_height e]; exact rises c
    have n : p≠r := by
      rintro rfl
      rw [back_height] at f
      exact d.not_ge f.le
    have z := rival_reduced red n
    rw [initial,List.length_cons]
    split
    next t =>
      have u : (Parity.opposite r).2=p.2 := by simp [Parity.opposite,t]
      have g := output_prepend e (Parity.opposite r)
      rw [Descent.back] at g
      have l := ih (a.copy d u f) z f (succeeds_tail c) g
      rw [u] at l
      omega
    next t =>
      have u : (Parity.opposite r).2≠p.2 := by
        change (!r.2)≠p.2
        intro h
        simp [← h] at t
      have l := (a.switch z d u f).2
      omega

theorem LocalShape.bound (t : LocalShape b q w s j)
    (a : succeeds b (q::w)=true) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) (n : q≠p) :
    initial p.2 (p::v)<(p::v).length ∧
      2*(initial p.2 (p::v) : ℤ)+3 ≤ height b (q::w)-j := by
  have d : height b (Parity.opposite p::q::w)<height b (q::w) := by
    rw [rival_height e,same_height e]; exact rises c
  have z := rival_reduced (succeeds_reduced a) n
  have u : (Parity.opposite p).2=q.2 := by
    by_contra f
    exact d.not_ge (switch_rise z f (rises a).le).le
  have x := (Descent.delayed d.le).1
  rw [straight_input u] at x
  have g := output_prepend e (Parity.opposite p)
  rw [Descent.back] at g
  have l := (t.start u (UnitRise.Shape.align t x).symm).must_turn z d (succeeds_tail c) g
  simp only [Parity.opposite,Bool.not_not] at l
  rw [initial,ite_eq_left rfl,List.length_cons]
  omega



theorem must_switch (t : LocalShape b q w s j)
    (a : succeeds b (q::w)=true) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) (n : q≠p) :
    5 ≤ height b (q::w)-j ∧ ∀ d, 0<Excess.minority d (p::v) := by
  obtain ⟨l,g⟩ := t.bound a c e n
  constructor
  · rw [initial,ite_eq_left rfl] at g
    omega
  intro d
  by_contra! h
  have aux (u : Walk) (z : Excess.minority d u=0) :
      ∀ p ∈ u, Prod.snd p=d := by
    simpa [Excess.minority,List.filter_eq_nil_iff] using z
  have eq (u : Walk) (z : ∀ p ∈ u, Prod.snd p=d) : initial d u=u.length := by
    induction u with
    | nil => rfl
    | cons r u ih =>
      rw [List.forall_mem_cons] at z
      rw [initial,z.1,ite_eq_left rfl,ih z.2,List.length_cons]
  have z := aux (p::v) (by omega)
  rw [z p List.mem_cons_self,eq (p::v) z] at l
  exact l.false
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Continuation
