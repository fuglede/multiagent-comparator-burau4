import Proofs.CompassPivotRooted

/-! Cancel the initial and final reflection in comparing two nonempty paths. Every remaining color must occur six times across the paths. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open ReflectionWords TurnCollection

def inner (d : Bool) (w : List Bool) :=
  route (next none d) w ++ (triangle (finish (next none d) w) ++ (route (next none d) w).reverse)

theorem tag_cons (d : Bool) (w : List Bool) :
    tag (d::w) = none :: (inner d w ++ [none]) := by
  simp [tag,inner,route,finish]

theorem inner_count (d : Bool) (w : List Bool) (i : Color) :
    (inner d w).count i = 2*(route (next none d) w).count i + 1 := by
  have he (j : Color) : (triangle j).count i = 1 := by
    rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> decide
  simp [inner,he]; omega

theorem spell_rev (l : List Color) : spelling l.reverse = (spelling l)⁻¹ := by
  induction l with
  | nil => simp [spelling]
  | cons i l ih =>
    have e : (symbol i)⁻¹ = symbol i := (mul_eq_one_iff_eq_inv'.mp (symbol_mul_self i)).symm
    rw [List.reverse_cons]
    simp [spelling,e] at ih ⊢
    rw [ih]

theorem spell_tag (d : Bool) (w : List Bool) :
    spelling (tag (d::w)) = symbol none * spelling (inner d w) * symbol none := by
  simp [tag_cons,spelling,mul_assoc]

variable {a b : Bool} {l r : List Bool}

theorem sameLine.colors (h : sameLine (a::l) (b::r) true)
    (hl : rooted (a::l)) (hr : rooted (b::r)) (hn : a::l ≠ b::r) (i : Color) :
    6 ≤ (route (next none a) l).count i + (route (next none b) r).count i := by
  have he : rep (spelling (tag (a::l))) = rep (spelling (tag (b::r))) := by
    rw [rep_spelling,rep_spelling,h.tag_eq]
  rw [spell_tag,spell_tag,map_mul,map_mul,map_mul,map_mul,mul_left_inj,mul_right_inj] at he
  let L := inner a l ++ (inner b r).reverse
  have hs : spelling L = spelling (inner a l) * (spelling (inner b r))⁻¹ := by
    rw [← spell_rev]
    simp [L,spelling]
  have hm : spelling L ≠ 1 := by
    rw [hs,ne_eq,mul_inv_eq_one]
    intro ht
    apply hn
    apply tag_injective
    exact spelling_injective hl.reduced hr.reduced (by rw [spell_tag,spell_tag,ht])
  have hc := spelling_counts L hm (by rw [hs,map_mul,map_inv,he,mul_inv_cancel]) i
  simp only [L,List.count_append,List.count_reverse,inner_count] at hc
  omega

theorem sameLine.length (h : sameLine (a::l) (b::r) true)
    (hl : rooted (a::l)) (hr : rooted (b::r)) (hn : a::l ≠ b::r) :
    18 ≤ l.length + r.length := by
  have total (L : List Color) :
      L.count none + L.count (some false) + L.count (some true) = L.length := by
    induction L with
    | nil => simp
    | cons c t ih => rcases c with _|(_|_) <;> simp <;> omega
  have hu := total (route (next none a) l)
  have hv := total (route (next none b) r)
  rw [route_length] at hu hv
  have := h.colors hl hr hn none
  have := h.colors hl hr hn (some true)
  have := h.colors hl hr hn (some false)
  omega

end
end Burau4.Compass.Pivot
