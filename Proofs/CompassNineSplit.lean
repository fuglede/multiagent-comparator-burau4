import Proofs.CompassNineCost

/-! A P step at the origin splits the direction path into
two pieces of displacement divisible by three. -/
namespace Burau4.Compass.Nine
open Hex OpenSlot
open scoped Fin.CommRing
noncomputable section

theorem origin_shift {s : Path} (ho : origin s) (i : Fin 6) :
    origin (s.map (· + i)) := by
  have he (j : Fin 6) : h (s.map (· + i)) j = h s (j-i) := by
    simpa using h_shift s (j-i) i
  simp only [origin,dx,dy,he] at ho ⊢
  fin_cases i <;> norm_num <;> try simp only [show -(1 : Fin 6) = 5 by decide,
    show -(2 : Fin 6) = 4 by decide,
    show -(3 : Fin 6) = 3 by decide,
    show -(4 : Fin 6) = 2 by decide,
    show -(5 : Fin 6) = 1 by decide]
  all_goals omega

theorem path_split (l r : List Bool) :
    ∃ i : Fin 6, path (l++r) = path l ++ (path r).map (· + i) := by
  induction l with
  | nil => exact ⟨0,by simp [path]⟩
  | cons d l ih =>
    obtain ⟨i,hi⟩ := ih
    refine ⟨i + (if d then 1 else 5),?_⟩
    cases d <;> simp [path,hi,List.map_map,Function.comp_def,add_assoc]

theorem origin_split {l r : List Bool} (hr : state r = 0)
    (hw : state (l++r) = 0) :
    ∃ p s, path (l++r) = p++s ∧ origin p ∧ origin s ∧
      p.length = l.count false ∧ s.length = r.count false := by
  have he : state (l++r) = state l := by
    clear hw
    induction l with
    | nil => exact hr
    | cons d l ih => rw [List.cons_append,state,ih,state]
  rw [he,state_zero] at hw
  obtain ⟨i,hi⟩ := path_split l r
  exact ⟨_,_,hi,hw,origin_shift ((state_zero r).mp hr) i,path_length _,
    by rw [List.length_map,path_length]⟩

theorem rest_split {w : List Bool} (h : 0 < rest w) :
    ∃ l r, w = l ++ true :: r ∧ state r = 0 := by
  induction w with
  | nil => simp [rest] at h
  | cons d w ih =>
    by_cases hw : 0 < rest w
    · obtain ⟨l,r,he,hr⟩ := ih hw
      exact ⟨d::l,r,by rw [he,List.cons_append],hr⟩
    cases d
    · exact (hw h).elim
    by_cases hs : state w = 0
    · exact ⟨[],w,rfl,hs⟩
    simp [rest,hs] at h
    contradiction

end
end Burau4.Compass.Nine
