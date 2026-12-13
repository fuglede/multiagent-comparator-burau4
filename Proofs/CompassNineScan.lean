import Proofs.CompassNineCompare

/-! Start the cube-root scan at any one of the nine points.
All starts are realized by short suffixes. -/
namespace Burau4.Compass.Nine
open OpenSlot
noncomputable section

def finish (i : I) : List Bool → I
  | [] => i
  | d :: r => move d (finish i r)

def hits (i : I) : List Bool → ℕ
  | [] => 0
  | true::r => hits i r + if finish i r = 0 then 1 else 0
  | false::r => hits i r

def fees (i : I) : List Bool → ℤ
  | [] => 0
  | true::r => fees i r
  | false::r => fees i r + qCost (finish i r)

theorem scan (w t : List Bool) :
    state (w++t) = finish (state t) w ∧
    rest (w++t) = hits (state t) w + rest t ∧
    qSum (w++t) = fees (state t) w + qSum t := by
  induction w with
  | nil => simp [hits,fees,finish]
  | cons d w ih =>
    cases d <;> simp [hits,fees,finish,state,rest,qSum,ih] <;> omega

theorem scan_append (i : I) (l r : List Bool) :
    finish i (l++r) = finish (finish i r) l ∧
    hits i (l++r) = hits (finish i r) l + hits i r ∧
    fees i (l++r) = fees (finish i r) l + fees i r := by
  induction l with
  | nil => simp [finish,hits,fees]
  | cons d l ih =>
    cases d <;> simp [finish,hits,fees,ih] <;> omega

theorem reachable (i : I) : ∃ t, state t = i := by
  let l : I → List Bool := ![[],[false],[true,false],[false,false],
    [false,false,false],[false,true,false],[true,false,false],
    [true,false,true,false],[true,true,false,true,false]]
  exact ⟨l i,by fin_cases i <;> rfl⟩

theorem scalar_scan {w : List Bool} {a : ℕ} (h : pencil w = scalar a) (i : I) :
    finish i w = i ∧ 4*(a : ℤ) = 3*((w.count true : ℤ) - hits i w) + fees i w := by
  obtain ⟨t,rfl⟩ := reachable i
  have he : rightSide (w++t) = (Polynomial.X^a : Polynomial ℤ) • rightSide t := by
    rw [rightSide,pencil_append,h,scalar,smul_mul_assoc,one_mul,smul_mul_assoc,rightSide]
  obtain ⟨hs,ht⟩ := compare he
  have ha := accumulated (w++t)
  have hb := accumulated t
  rw [hs,ht,(scan w t).2.1,(scan w t).2.2,List.count_append] at ha
  rw [(scan w t).1] at hs
  exact ⟨hs,by omega⟩

theorem fees_bound (i : I) (w : List Bool) :
    -(w.count false : ℤ) ≤ fees i w ∧ fees i w ≤ 4*w.count false := by
  induction w with
  | nil => simp [fees]
  | cons d w ih =>
    have he (j : I) : -1 ≤ qCost j ∧ qCost j ≤ 4 := by fin_cases j <;> decide
    have := he (finish i w)
    cases d <;> simp [fees] <;> omega

end
end Burau4.Compass.Nine
