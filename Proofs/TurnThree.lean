import Proofs.TurnDensity

/-! The three-run lower bound must be sharp on a decagon. There
are only three or four strict comparisons of each sign. -/
namespace Burau4.TurnCollection.Interior
open Peak
open scoped Fin.NatCast

private theorem signs (l : List (List ℤ)) [NeZero l.length] (ht : Cycle l) :
    2 < (starts fun i => decide (delta l i ≤ 0)).card ∧
    2 < (starts fun i => decide (delta l i < 0)).card := by
  constructor <;> apply three_runs l 0 ht.reduced ht.closed (zero_allowed l ht.reduced) <;>
    intro i <;> simp only [delta,left,right,Pi.zero_apply,zero_add,Int.cast_le] <;>
    split <;> rename_i hh <;> simp at hh <;> omega

private theorem wrap8 : (8 : Fin 10)+1+1 = 0 := by decide
private theorem wrap9 : (9 : Fin 10)+1+1 = 1 := by decide

private theorem ten_room {a b c d e f g h i j : List ℤ} (ht : Cycle [a,b,c,d,e,f,g,h,i,j]) :
    let l := [a,b,c,d,e,f,g,h,i,j]
    letI : NeZero l.length := ⟨by simp [l]⟩
    weight (fun i => decide (delta l i < 0)) ≤ room (fun i => decide (delta l i ≤ 0)) := by
  intro l
  let : NeZero l.length := ⟨by simp [l]⟩
  have d0 : delta l (0 : Fin 10) = difference a c := rfl
  have d1 : delta l (1 : Fin 10) = difference b d := rfl
  have d2 : delta l (2 : Fin 10) = difference c e := rfl
  have d3 : delta l (3 : Fin 10) = difference d f := rfl
  have d4 : delta l (4 : Fin 10) = difference e g := rfl
  have d5 : delta l (5 : Fin 10) = difference f h := rfl
  have d6 : delta l (6 : Fin 10) = difference g i := rfl
  have d7 : delta l (7 : Fin 10) = difference h j := rfl
  have d8 : delta l (8 : Fin 10) = difference i a := by
    unfold delta
    rw [show (8 : Fin l.length)+1+1 = (0 : Fin l.length) from wrap8]
    rfl
  have d9 : delta l (9 : Fin 10) = difference j b := by
    unfold delta
    rw [show (9 : Fin l.length)+1+1 = (1 : Fin l.length) from wrap9]
    rfl
  have h1 := ht.advance
  have h2 := h1.advance
  have h3 := h2.advance
  have h4 := h3.advance
  have h5 := h4.advance
  have h6 := h5.advance
  have h7 := h6.advance
  have h8 := h7.advance
  have h9 := h8.advance
  apply enough_room (delta l)
  all_goals simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9]
  · exact ht.flank
  · exact h1.flank
  · exact h2.flank
  · exact h3.flank
  · exact h4.flank
  · exact h5.flank
  · exact h6.flank
  · exact h7.flank
  · exact h8.flank
  · exact h9.flank

def three (x : Fin n → Bool) [NeZero n] :=
  (starts x).card = 3 ∧
    3 ≤ (Finset.univ.filter fun i => x i = false).card ∧
    (Finset.univ.filter fun i => x i = false).card ≤ 4

private theorem of_weight {x : Fin 10 → Bool} (h : (starts x).card = 3 ∧
    6 ≤ weight x ∧ weight x ≤ 7) : three x := by
  have he (x : Fin 10 → Bool) :
      weight x + (Finset.univ.filter fun i => x i = false).card = 10 := by
    simpa [weight] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun i => x i = true)
  have := he x
  exact ⟨h.1,by omega⟩

private theorem ten_three (l : List (List ℤ)) [NeZero l.length] (ht : Cycle l)
    (hl : l.length = 10) : three (fun i => decide (delta l i ≤ 0)) := by
  have hs := signs l ht
  iterate 10
    obtain _|⟨a,l⟩ := l
    · simp at hl
  have hn : l = [] := by simpa using hl
  subst l
  exact of_weight (density _ _ hs.1 hs.2 (ten_room ht))

private theorem cast_two {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) (i : Fin m) :
    Fin.cast h (i+1+1) = Fin.cast h i + 1 + 1 := by cases h; rfl

private theorem cast_three {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (x : Fin m → Bool) (y : Fin n → Bool) (he : ∀ i, x i = y (Fin.cast h i))
    (hx : three x) : three y := by
  cases h
  have hh : x = y := funext he
  rwa [← hh]

private theorem map_delta {l : List (List ℤ)} [NeZero l.length] [NeZero (l.map mirror).length]
    (hr : Reduced l) (i : Fin (l.map mirror).length) :
    delta (l.map mirror) i = -delta l (Fin.cast (List.length_map mirror) i) := by
  let k := Fin.cast (show (l.map mirror).length = l.length from (List.length_map mirror)) i
  have hg (j : Fin (l.map mirror).length) :
      info (l.map mirror) j = profile (mirror (l.get (Fin.cast (List.length_map mirror) j))) := by
    simp only [info,List.getElem_map]
    rfl
  unfold delta
  rw [hg,hg,cast_two]
  exact mirror_diff (hr _ (List.get_mem l k)).1 (hr _ (List.get_mem l (k+1+1))).1

/-- Count the cyclic strict positive and negative runs, assigning
all ties the opposite sign. Each sign occupies just three or four
positions, in exactly three runs. -/
theorem decagon_three (l : List (List ℤ)) [NeZero l.length] (hr : Reduced l)
    (hl : l.length = 10) (he : matrixPath l = 1) :
    three (fun i => decide (delta l i ≤ 0)) ∧ three (fun i => decide (0 ≤ delta l i)) := by
  have ht : Cycle l := ⟨hr,he⟩
  have hn : (l.map mirror).length = 10 := by simpa using hl
  have : NeZero (l.map mirror).length := ⟨by omega⟩
  refine ⟨ten_three l ht hl,cast_three (List.length_map mirror) _ _ ?_ (ten_three _ ht.mirror hn)⟩
  intro i
  simp only [map_delta hr,neg_nonpos]

end Burau4.TurnCollection.Interior
