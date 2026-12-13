import Proofs.TurnSingles
import Proofs.TurnFlanks

/-! Any nonempty reduced identity at the ten-turn boundary has
at least three nonsingleton segments. In particular every reduced
identity with ten or more turns uses at least fourteen atoms. -/
namespace Burau4.TurnCollection
open Interior

def longCount (l : List (List ℤ)) := l.countP (fun w => decide (2 ≤ w.length))

variable {l p q : List (List ℤ)} {w : List ℤ}

private theorem fewer (hr : Reduced l) : l.length + longCount l ≤ mass l := by
  induction l with
  | nil => simp [mass,longCount]
  | cons w l ih =>
    have := ih (fun a ha => hr a (List.mem_cons_of_mem _ ha))
    have hw := List.length_pos_iff.mpr (hr w (by simp)).1
    simp only [mass,longCount,List.length_cons,List.flatten_cons,List.length_append,
      List.countP_cons,decide_eq_true_eq] at *
    split <;> omega

private theorem odd_height (h : ∀ w ∈ l, w.length % 2 ≠ 0) (n : ℤ) :
    height l n = n - l.length := by
  induction l with
  | nil => simp [height]
  | cons w l ih =>
    rw [height,ite_eq_right (h w (by simp)),ih (fun a ha => h a (by simp [ha]))]
    simp only [List.length_cons,Nat.cast_succ]; omega

private theorem some_even (h : ∀ n, height l n = n) (hl : 0 < l.length) :
    ∃ w ∈ l, w.length % 2 = 0 := by
  by_contra! hh
  have := odd_height hh 0
  rw [h] at this
  omega

private theorem even_again (h : ∀ n, height (w::l) n = n) (hw : w.length % 2 = 0) :
    ∃ v ∈ l, v.length % 2 = 0 := by
  by_contra! hh
  have := h 1
  rw [height,ite_eq_left hw,odd_height hh] at this
  have := h 0
  rw [height,ite_eq_left hw,odd_height hh] at this
  omega

private theorem at_least_two (hc : Cycle l) (hl : 0 < l.length) :
    2 ≤ longCount l := by
  obtain ⟨a,ha,he⟩ := some_even (height_eq hc.closed) hl
  have := List.length_pos_iff.mpr (hc.reduced _ ha).1
  obtain ⟨p,q,rfl⟩ := List.append_of_mem ha
  have hv : Cycle (a::(q++p)) := hc.rotate
  obtain ⟨v,hv',he'⟩ := even_again (height_eq hv.closed) he
  have := List.length_pos_iff.mpr (hv.reduced v (by simp [hv'])).1
  have hn : 0 < longCount (q++p) :=
    List.countP_pos_iff.mpr ⟨v,hv',decide_eq_true (by omega)⟩
  simp only [longCount,List.countP_append,List.countP_cons,decide_eq_true_eq] at *
  split <;> omega

private theorem only_single (hr : Reduced l) (hz : longCount l = 0) :
    ∀ x ∈ l, x.length = 1 := by
  intro x hx
  have := List.length_pos_iff.mpr (hr _ hx).1
  have hn : ¬2 ≤ x.length := by
    intro he
    have hp : 0 < longCount l := List.countP_pos_iff.mpr ⟨x,hx,decide_eq_true he⟩
    omega
  omega

private theorem singles_height (hs : ∀ x ∈ p, x.length = 1) (q : List (List ℤ)) (n : ℤ) :
    height (p++q) n = height q n - p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.cons_append,height,hs a (by simp),List.length_cons,Nat.cast_succ]
    rw [ih (fun x hx => hs x (by simp [hx]))]
    omega

private theorem four (hs : ∀ x ∈ p, x.length = 1) (hn : p.length = 4) :
    ∃ a b c d : ℤ, p = [[a],[b],[c],[d]] := by
  obtain ⟨w,x,y,z,rfl⟩ := List.length_eq_four.mp hn
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (hs w (by simp))
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (hs x (by simp))
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (hs y (by simp))
  obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp (hs z (by simp))
  exact ⟨_,_,_,_,rfl⟩

private theorem split_opposite {v : List ℤ} (hc : Cycle (w::(p++v::q)))
    (hw : 2 ≤ w.length) (ha : w.length % 2 = 0)
    (hv : 2 ≤ v.length) (hb : v.length % 2 = 0)
    (hl : (w::(p++v::q)).length = 10) (ht : longCount (w::(p++v::q)) ≤ 2) : False := by
  simp only [longCount,List.countP_append,List.countP_cons,decide_eq_true_eq,
    hw,hv,ite_true] at ht
  have hp := only_single (l := p) (fun x hx => hc.reduced x (by simp [hx]))
    (by unfold longCount; omega)
  have hq := only_single (l := q) (fun x hx => hc.reduced x (by simp [hx]))
    (by unfold longCount; omega)
  have hh := height_eq hc.closed 0
  rw [height,ite_eq_left ha,singles_height hp,height,ite_eq_left hb,
    odd_height (fun x hx => by rw [hq x hx]; decide)] at hh
  simp only [List.length_cons,List.length_append] at hl
  obtain ⟨a,b,c,d,rfl⟩ := four hp (by omega)
  obtain ⟨e,f,g,h,rfl⟩ := four hq (by omega)
  exact Sides.no_opposite (a := a) (b := b) (c := c) (d := d)
    (e := e) (f := f) (g := g) (h := h) (w := v) hc.reduced hw hc.closed

/-- At the ten-turn boundary at least three of the segments
contain more than one atom, regardless of how long they are. -/
theorem long_decagon (hr : Reduced l) (hl : l.length = 10) (he : matrixPath l = 1) :
    3 ≤ longCount l := by
  by_contra! ht
  have hc : Cycle l := ⟨hr,he⟩
  obtain ⟨w,hw,ha⟩ := some_even (height_eq he) (by omega)
  have := List.length_pos_iff.mpr (hr _ hw).1
  obtain ⟨x,y,rfl⟩ := List.append_of_mem hw
  have hg : Cycle (w::(y++x)) := hc.rotate
  have hl' : (w::(y++x)).length = 10 := by
    simp only [List.length_append,List.length_cons] at hl ⊢
    omega
  have ht' : longCount (w::(y++x)) ≤ 2 := by
    simp only [longCount,List.countP_append,List.countP_cons] at ht ⊢
    omega
  obtain ⟨v,hv,hb⟩ := even_again (height_eq hg.closed) ha
  have := List.length_pos_iff.mpr (hg.reduced v (by simp [hv])).1
  obtain ⟨p,q,hpq⟩ := List.append_of_mem hv
  rw [hpq] at hg hl' ht'
  exact split_opposite hg (by omega) ha (by omega) hb hl' ht'

private theorem parity (l : List (List ℤ)) :
    height l 1 - height l 0 =
      if (mass l + l.length) % 2 = 0 then 1 else -1 := by
  induction l with
  | nil => simp [height,mass]
  | cons w l ih =>
    simp only [height,mass,List.flatten_cons,List.length_append,List.length_cons] at ih ⊢
    split_ifs at ih ⊢ <;> omega

/-- Ten turns need at least four extra atoms, and twelve or more
turns always need at least two. -/
theorem mass_ge_fourteen (hr : Reduced l) (hl : 10 ≤ l.length)
    (hp : l.length % 2 = 0) (he : matrixPath l = 1) : 14 ≤ mass l := by
  have hb := fewer hr
  have ht := parity l
  rw [height_eq he,height_eq he] at ht
  have hc := at_least_two (show Cycle l from ⟨hr,he⟩) (by omega)
  by_cases hn : l.length = 10
  · have := long_decagon hr hn he
    split at ht <;> omega
  omega

end Burau4.TurnCollection
