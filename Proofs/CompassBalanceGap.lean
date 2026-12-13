import Proofs.CompassBalanceDecode

/-! An integer scan at one Laurent end. None denotes a zero copied entry. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

abbrev Offset := Option ℤ

def Shape (v : Col) (h : ℤ) (r : Offset) : Prop :=
  LevelAt v h ∧ match r with
    | none => v.y=0
    | some i => Col.Peak v.y (h+i)

def clear (d : Bool) (k : ℤ) (r : Offset) : Bool :=
  if d then decide (k≠0) else decide (r≠some (-k))

def growth (d : Bool) (k : ℤ) (r : Offset) : ℤ :=
  if d then max k 0 + 1 else
    match r with
    | none => 1
    | some i => max (i+k) 0 + 1

def next (d : Bool) (k : ℤ) (r : Offset) : Offset :=
  if d then r.map (fun i => i-k-growth d k r)
  else some (-k-growth d k r)

variable {v : Col} {h i k : ℤ} {r : Offset} {d : Bool}

theorem growth_pos (d : Bool) (k : ℤ) (r : Offset) : 0<growth d k r := by
  cases d <;> cases r <;> simp only [growth] <;> split_ifs <;> omega

theorem Shape.level (a : Shape v h r) (t : clear d k r) :
    LevelAt (Col.step (pivot d k v)) (h+growth d k r) := by
  let w := pivot d k v
  have c : Col.Peak w.c h := by cases d <;> exact a.1.c
  have low (p : Col.Cap w.y (h-1)) : LevelAt (Col.step w) (h+1) :=
    ⟨(dominated p c).1,(dominated p c).2⟩
  have high (j : ℤ) (p : Col.Peak w.y j) (e : h < j) : LevelAt (Col.step w) (j+1) :=
    ⟨(dominant p c.cap e).1,(dominant p c.cap e).2⟩
  cases d
  · cases r
    · have y : v.y=0 := a.2
      exact low (by change Col.Cap (T k*v.y) _; rw [y,mul_zero]; exact cap_zero _)
    · rename_i i
      have g : Col.Peak w.y (k+(h+i)) := (show Col.Peak v.y (h+i) from a.2).shift k
      simp [clear] at t
      simp only [growth,Bool.false_eq_true,ite_false]
      by_cases e : h < k+(h+i)
      · rw [show h+(max (i+k) 0+1)=k+(h+i)+1 by omega]
        exact high _ g e
      rw [show h+(max (i+k) 0+1)=h+1 by omega]
      exact low (g.cap.mono (by omega))
  have g : Col.Peak w.y (k+h) := a.1.x.shift k
  simp [clear] at t
  simp only [growth,ite_true]
  by_cases e : 0<k
  · rw [show h+(max k 0+1)=k+h+1 by omega]
    exact high _ g (by omega)
  rw [show h+(max k 0+1)=h+1 by omega]
  exact low (g.cap.mono (by omega))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
