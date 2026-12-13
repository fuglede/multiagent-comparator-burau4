import Proofs.TurnThree

/-! Compare the two scans across every cut of a cyclic word.
Only successful pairs impose a condition. -/
namespace Burau4.TurnCollection.Interior

def checkSide (a b c : List ℤ) (x y : Summary) : Bool :=
  decide (seam a b c + x.diff = 0) && decide (sgn b*x.prev+x.lead = 0) &&
  match x.det with
  | none => true
  | some r => decide (y.lead * (r - sgn b * ratio b * x.prev * x.prev) =
      x.lead * x.prev * (if y.synced then 0 else if a.length = 1 then y.prev else 0))

private theorem side {a b c : List ℤ} {x y : Summary}
    (h : Meets a b c x ∧ Residual a b x y) : checkSide a b c x y = true := by
  unfold checkSide
  cases hd : x.det with
  | none => simp [h.1.1,h.1.2]
  | some r => simp only [h.1.1,h.1.2,h.2 r hd,decide_true,Bool.and_self]

def comparePaths (p q : List (List ℤ)) : Bool :=
  match p,q with
  | b::c::_,a::d::_ =>
    match recover (sites p),recover (sites q) with
    | some x,some y => checkSide a b c x y && checkSide b a d y x
    | _,_ => true
  | _,_ => true

theorem Joint.compare {p q : List (List ℤ)} {w : List ℤ} (h : Joint p q w) :
    comparePaths p q = true := by
  match p,q with
  | [],_ | [_],_ | _:: _::_,[] | _:: _::_,[_] => rfl
  | b::c::p,a::d::q =>
    unfold comparePaths
    cases hx : recover (sites (b::c::p)) <;> cases hy : recover (sites (a::d::q)) <;> try rfl
    have hh := h.matching hx hy
    exact Bool.and_eq_true_iff.mpr ⟨side hh.1,side hh.2⟩

/-- Omit the first turn and place the far cut after i more turns. -/
def fromAnchor (l : List (List ℤ)) : Bool :=
  (List.range l.length).all fun i => comparePaths (l.tail.drop i) (backwards (l.tail.take i))

def scans (l : List (List ℤ)) : Bool :=
  (List.range l.length).all fun j => fromAnchor (l.drop j ++ l.take j)

theorem Cycle.pair_at {w : List ℤ} {l : List (List ℤ)} (h : Cycle (w::l)) (i : ℕ) :
    comparePaths (l.drop i) (backwards (l.take i)) = true := by
  have hh : Cycle ((w::l.take i) ++ l.drop i) := by simpa using h
  exact (joint_of_path (p := l.drop i) (q := l.take i) hh.rotate.reduced hh.rotate.closed).compare

theorem Cycle.scans {l : List (List ℤ)} (h : Cycle l) : Interior.scans l = true := by
  apply List.all_eq_true.mpr
  intro j _
  have hh := Cycle.rotate (p := l.take j) (q := l.drop j) (by rwa [List.take_append_drop])
  generalize l.drop j ++ l.take j = r at hh ⊢
  cases r with
  | nil => rfl
  | cons w r => exact List.all_eq_true.mpr fun i _ => hh.pair_at i

end Burau4.TurnCollection.Interior

namespace Burau4.TurnCollection
open Interior

theorem faithful_iff_scans :
    Faithful ↔ ∀ (l : List (List ℤ)) [NeZero l.length], Reduced l →
      admissible l = true → Windows.allSplits l = true → threeRuns l = true →
      (∀ a, Peak.feasible l a = true → 2 < (Peak.starts a).card) →
      allCuts l = true → scans l = true → scans (l.map mirror) = true →
      (l.length = 10 → (∃ i j, i ≠ j ∧ singletonTie l i ∧ singletonTie l j) ∧
        three (fun i => decide (Peak.delta l i ≤ 0)) ∧
        three (fun i => decide (0 ≤ Peak.delta l i))) →
      matrixPath l ≠ 1 := by
  rw [faithful_iff_decagon_ties]
  refine ⟨fun h l _ hr ha hw ht hp hi _ _ h10 => h l hr ha hw ht hp hi (fun hl => (h10 hl).1),?_⟩
  intro h l _ hr ha hw ht hp hi h10 he
  have hc : Cycle l := ⟨hr,he⟩
  exact h l hr ha hw ht hp hi hc.scans hc.mirror.scans
    (fun hl => ⟨h10 hl,decagon_three l hr hl he⟩) he

end Burau4.TurnCollection
