import Proofs.CompassIncidenceDescent

/-! Construct a vertex prefix from the degree drops. The Boolean tracks the current frame. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


def oriented (d : Bool) (x : F2) := if d then mirror (vec x) else vec x

theorem oriented_turn (i : ℤ) (x : F2) (d : Bool) :
    oriented d (color d ^ i * x) = turn i (oriented d x) := by
  cases d
  · exact turn_axis i x
  · simp [oriented,turn_other,mirror_twice]

theorem oriented_flip (d : Bool) (x : F2) :
    oriented (!d) x = mirror (oriented d x) := by
  cases d <;> simp [oriented,mirror_twice]

def finish (d : Bool) : List Letter := if d then [(false,1)] else []

theorem finish_hit {d : Bool} {x : F2} (h : onLine (oriented d x)) :
    hit (prod (finish d)*x) := by
  cases d
  · rw [finish,ite_eq_right (by decide),prod_nil,one_mul]
    exact h
  · change hit (prod [(false,1)]*x)
    rw [prod_cons,prod_nil,mul_one]
    change onLine (vec (color false ^ (1:ℤ)*x))
    rw [turn_axis]; exact on_mirror h

open scoped Classical in
def route : ℕ → Coord → Bool → List Letter
  | 0, p, d => finish d ++ [(d,-offset p)]
  | n+1, p, d =>
    (if onLine (align p) ∨ mass p < mass (peel p) + 3 then finish d
     else route n (peel p) (!d)) ++ [(d,-offset p)]

theorem route_length (n : ℕ) (p : Coord) (d : Bool) : (route n p d).length ≤ n+2 := by
  have he (e : Bool) : (finish e).length ≤ 1 := by cases e <;> decide
  induction n generalizing p d with
  | zero => rw [route,List.length_append]; simp; exact he d
  | succ n ih =>
    rw [route,List.length_append,List.length_singleton]
    split
    · have := he d; omega
    · have := ih (peel p) (!d); omega

theorem route_hit {n : ℕ} {x : F2} {d : Bool} {p : Coord}
    (h : Reach p) (e : oriented d x = p) (hm : mass p / 3 ≤ n) :
    hit (prod (route n p d)*x) := by
  induction n generalizing p x d with
  | zero =>
    rw [route,prod_append,prod_cons,prod_nil,mul_one,mul_assoc]
    apply finish_hit
    rw [oriented_turn,e]
    exact (check_iff 0 p hm).mpr h
  | succ n ih =>
    rw [route,prod_append,prod_cons,prod_nil,mul_one,mul_assoc]
    split
    next ht =>
      apply finish_hit
      rw [oriented_turn,e]
      by_contra hn
      have := h.decreases hn
      exact ht.elim hn (by omega)
    next ht =>
      push Not at ht
      exact ih ((reach_peel _).mpr h) (by rw [oriented_flip,oriented_turn,e]; rfl) (by omega)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence
