import Proofs.CompassPivotTag

/-! A terminal Q prevents cancellation on the return side of the triangle. Thus the reduced spelling recovers the path. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open ReflectionWords TurnCollection

def rooted (w : List Bool) := w = [] ∨ ∃ r, w = r ++ [false]

theorem triangle_eq (i : Color) : triangle i = [i,next i true,next i false] := by
  rcases i with _|(_|_) <;> rfl

theorem tag_length (w : List Bool) : (tag w).length = 2*w.length+3 := by
  simp [tag,triangle_eq,route_length]; omega

theorem tag_injective : Function.Injective tag := by
  intro l r e
  have he := congrArg List.length e
  rw [tag_length,tag_length] at he
  apply route_inj (i := none)
  have ht (w : List Bool) : tag w =
      (route none w ++ [finish none w]) ++
        ([next (finish none w) true,next (finish none w) false] ++ (route none w).reverse) := by
    simp [tag,triangle_eq]
  rw [ht,ht] at e
  exact List.append_inj_left e (by simp [route_length]; omega)

theorem rooted.reduced {w : List Bool} (h : rooted w) : (tag w).IsChain (· ≠ ·) := by
  have hh := route_chain none w
  have hr := List.isChain_reverse.mpr ((List.isChain_append.mp hh).1.imp (fun _ _ h => Ne.symm h))
  have ht : (triangle (finish none w)).IsChain (· ≠ ·) := by
    generalize finish none w = i
    rcases i with _|(_|_) <;> decide
  rw [tag]
  refine List.isChain_append.mpr ⟨(List.isChain_append.mp hh).1,
    List.isChain_append.mpr ⟨ht,hr,?_⟩,?_⟩
  · rw [List.head?_reverse]
    rcases h with rfl|⟨r,rfl⟩
    · simp [route]
    · rw [finish_append,route_append,List.getLast?_append]
      generalize finish none r = j
      rcases j with _|(_|_) <;> simp [route,finish,triangle_eq,next]
  · rw [triangle_eq]
    simpa using (List.isChain_append.mp hh).2.2

theorem sameLine.injective (hf : Faithful) {l r : List Bool} (h : sameLine l r true)
    (hl : rooted l) (hr : rooted r) : l = r := by
  have he : spelling (tag l) = spelling (tag r) :=
    extended_injective hf (by
      change rep _ = rep _
      rw [rep_spelling,rep_spelling,h.tag_eq])
  exact tag_injective (spelling_injective hl.reduced hr.reduced he)

end
end Burau4.Compass.Pivot
