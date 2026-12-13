import Proofs.CompassSignalStairs

/-! Linear tests in stair coordinates. The test sequence is a quadratic plus periods two and three. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

structure Curve where
  u : ℤ
  v : ℤ
  w : ℤ
  alt : ℤ
  x : ℤ
  y : ℤ
  deriving DecidableEq, Repr

def Curve.head (t : Curve) := t.u + t.alt + t.x
def Curve.next (t : Curve) : Curve :=
  ⟨t.u+t.v,t.v+t.w,t.w,-t.alt,t.y,-t.x-t.y⟩

def pairing : Curve → List ℤ → ℤ
  | _, [] => 0
  | t, i::l => t.head*i + pairing t.next l

def evaluate (t : Curve) (s : Counts) : ℤ :=
    3*t.u*(s.a+2*s.b) + 3*t.v*(s.b+2*s.c) + 3*t.w*(s.c+2*s.d)
  + 3*t.alt*s.a + (4*t.x+2*t.y)*s.a + (t.x-t.y)*s.x - (t.x+2*t.y)*s.y

theorem evaluate_up (t : Curve) (s : Counts) (i : ℤ) :
    evaluate t (up i s) = 3*t.head*(i+2*s.a) + evaluate t.next s := by
  simp only [evaluate,up,Curve.head,Curve.next]
  ring

theorem pairing_stats (t : Curve) (p : List ℤ) :
    3 * pairing t (stairs p) = evaluate t (stats p) := by
  induction p generalizing t with
  | nil => simp [stairs,pairing,evaluate,stats,ascent,count,start]
  | cons i p ih =>
    rw [stairs,pairing,stats_cons,evaluate_up,stats_sum,← ih]
    ring

theorem pairing_equal {p q : List ℤ} (h : pathM p = pathM q) (t : Curve) :
    pairing t (stairs p) = pairing t (stairs q) := by
  have he := pairing_stats t p
  rw [stats_equal h,← pairing_stats] at he
  omega

def cost (D : ℤ) (t : Curve) (l : List ℤ) := D * normSq l - 2*pairing t l

theorem cost_equal {p q : List ℤ} (h : pathM p = pathM q) (D : ℤ) (t : Curve) :
    cost D t (stairs p) = cost D t (stairs q) := by
  rw [cost,cost,norm_equal h,pairing_equal h]

theorem cost_cons (D : ℤ) (t : Curve) (i : ℤ) (l : List ℤ) :
    cost D t (i::l) = D * i^2 - 2*t.head*i + cost D t.next l := by
  rw [cost,cost,normSq,pairing]
  ring

end
end Burau4.Compass.Signal
