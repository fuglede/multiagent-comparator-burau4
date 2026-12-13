import Proofs.TurnSquare

/-! Lower bounds on the lengths of signed free words, reduced reflection
words and odd cyclic reflection lists in the square criterion. -/
namespace Burau4.TurnCollection
open ReflectionWords NormalizedReflectionFrame
noncomputable section

private def pairs : Bool × Bool → List Color
  | (false,true) => [some false,none]
  | (false,false) => [none,some false]
  | (true,true) => [none,some true]
  | (true,false) => [some true,none]

private theorem pairs_value (x : Bool × Bool) :
    spelling (pairs x) = embed (FreeGroup.mk [x]) := by
  have inv (c : Color) : (symbol c)⁻¹ = symbol c :=
    (mul_eq_one_iff_eq_inv'.mp (symbol_mul_self _)).symm
  have hu : symbol (some false) * symbol none = embed (FreeGroup.of false) := by
    rw [← axis_times_swap,mul_assoc,symbol_mul_self,mul_one]
  have hn (i : Bool) : (FreeGroup.mk [(i,false)] : F) = (FreeGroup.of i)⁻¹ := by
    rw [FreeGroup.of,FreeGroup.inv_mk]
    rfl
  rcases x with ⟨_|_,_|_⟩ <;> simp only [spelling,pairs,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]
  · rw [hn,map_inv,← hu,mul_inv_rev,inv,inv]
  · exact hu
  · rw [hn,map_inv,← swap_times_edge,mul_inv_rev,inv,inv]
  · exact swap_times_edge

private theorem expand (L : List (Bool × Bool)) :
    spelling (L.flatMap pairs) = embed (FreeGroup.mk L) := by
  induction L with
  | nil => exact (map_one embed).symm
  | cons x L ih =>
    rw [List.flatMap_cons,show FreeGroup.mk (x::L) = FreeGroup.mk [x] * FreeGroup.mk L from
      (FreeGroup.mul_mk (L₁ := [x]) (L₂ := L)).symm,map_mul,← pairs_value,← ih]
    simp [spelling]

private theorem expand_count (L : List (Bool × Bool)) (b : Bool) :
    (L.flatMap pairs).count (some b) = (L.map Prod.fst).count b := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rcases x with ⟨_|_,_|_⟩ <;> cases b <;> simp [pairs,ih]

/-- Count both orientations of either folding generator. This works
for any spelling, including one with free cancellations. -/
theorem fold_count (L : List (Bool × Bool)) (hk : rho (foldFree (FreeGroup.mk L)) = 1)
    (hn : FreeGroup.mk L ≠ 1) (b : Bool) : 14 ≤ (L.map Prod.fst).count b := by
  rw [← expand_count]
  apply spelling_counts
  · rw [expand]
    exact fun h => hn (SemidirectProduct.inl_injective (h.trans (map_one embed).symm))
  · rw [expand,extendedFolded_inl]
    exact (rho_eq_one_iff _).mp hk

theorem fold_length (w : F) (hk : rho (foldFree w) = 1) (hn : w ≠ 1) :
    28 ≤ w.toWord.length := by
  have h (b : Bool) := fold_count w.toWord (by rwa [FreeGroup.mk_toWord])
    (by rwa [FreeGroup.mk_toWord]) b
  have hsum (L : List Bool) : L.count true + L.count false = L.length := by
    induction L with
    | nil => rfl
    | cons b L ih => cases b <;> simp <;> omega
  have e := hsum (w.toWord.map Prod.fst)
  rw [List.length_map] at e
  have := h true
  have := h false
  omega


/- Realize the three involutions on stacks, fixing malformed heads.
On a reduced word, evaluating at the empty stack recovers the word. -/
private def toggle (c : Color) (L : List Color) : List Color :=
  if L.head? = some c then
    if L.tail.head? = some c then L else L.tail
  else c::L

private theorem twice (c : Color) (L : List Color) : toggle c (toggle c L) = L := by
  cases L with
  | nil => simp [toggle]
  | cons x L =>
    by_cases h : x = c
    · subst x
      by_cases e : L.head? = some c <;> simp [toggle,e]
    · simp [toggle,h]

private def push (c : Color) : Equiv.Perm (List Color) :=
  ⟨toggle c,toggle c,twice c,twice c⟩

private theorem decode :
    ∃ f : G →* Equiv.Perm (List Color), ∀ K : List Color, K.IsChain (· ≠ ·) → f (spelling K) [] = K := by
  have hp (c : Color) : push c * push c = 1 := Equiv.ext (twice c)
  obtain ⟨f,hf⟩ := lift_colors push hp
  have h (K : List Color) (hc : K.IsChain (· ≠ ·)) : f (spelling K) [] = K := by
    induction K with
    | nil => simp [spelling]
    | cons c K ih =>
      have hh : K.head? ≠ some c := by
        intro e
        exact (List.isChain_cons.mp hc).1 c e rfl
      rw [show spelling (c::K) = symbol c * spelling K from rfl,map_mul,hf,
        Equiv.Perm.mul_apply,ih (List.isChain_cons.mp hc).2]
      exact ite_eq_right hh
  exact ⟨f,h⟩

theorem spelling_injective {L K : List Color}
    (hl : L.IsChain (· ≠ ·)) (hk : K.IsChain (· ≠ ·)) (e : spelling L = spelling K) : L = K := by
  obtain ⟨f,h⟩ := decode
  exact (h L hl).symm.trans ((congrArg (fun x => f x []) e).trans (h K hk))

theorem spelling_ne_one (L : List Color) (hr : L.IsChain (· ≠ ·)) (hn : L ≠ []) :
    spelling L ≠ 1 := by
  obtain ⟨f,h⟩ := decode
  intro e
  have he := h L hr
  rw [e,map_one] at he
  exact hn he.symm

theorem reflection_count (L : List Color) (hr : L.IsChain (· ≠ ·)) (hn : L ≠ [])
    (he : eval L = 1) (c : Color) : 14 ≤ L.count c :=
  spelling_counts L (spelling_ne_one L hr hn) ((rep_spelling L).trans he) c

private theorem totals (L : List Color) :
    L.count none + L.count (some false) + L.count (some true) = L.length := by
  induction L with
  | nil => rfl
  | cons c L ih => rcases c with _|(_|_) <;> simp <;> omega

theorem reflection_length (L : List Color) (hr : L.IsChain (· ≠ ·)) (hn : L ≠ [])
    (he : eval L = 1) : 42 ≤ L.length := by
  rw [← totals]
  exact Nat.add_le_add (Nat.add_le_add (reflection_count _ hr hn he _)
    (reflection_count _ hr hn he _)) (reflection_count _ hr hn he _)

theorem square_count (L : List Color) (hr : L.IsChain (· ≠ ·))
    (hc : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b) (hn : L ≠ [])
    (he : eval L ^ 2 = 1) (c : Color) : 7 ≤ L.count c := by
  have h := reflection_count (L++L) (List.isChain_append.mpr ⟨hr,hr,hc⟩)
    (by simp [hn]) (by simpa [eval,pow_two] using he) c
  rw [List.count_append] at h
  omega

theorem odd_square_count (L : List Color) (hr : L.IsChain (· ≠ ·))
    (hc : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b) (hp : L.length % 2 = 1)
    (he : eval L ^ 2 = 1) (c : Color) : 8 ≤ L.count c := by
  have hn : L ≠ [] := by intro e; simp [e] at hp
  have hs : spelling (L++L) = spelling L ^ 2 := by simp [spelling,pow_two]
  have h := spelling_ne_one (L++L) (List.isChain_append.mpr ⟨hr,hr,hc⟩) (by simp [hn])
  rw [hs] at h
  exact square_spelling_counts L hp h (by rw [map_pow,rep_spelling,he]) c

/-- It suffices to rule out cyclic odd squares with at least eight
occurrences of each reflection, hence at least twenty-five letters. -/
theorem faithful_iff_square_counts :
    Faithful ↔ ∀ L : List Color, L.IsChain (· ≠ ·) →
      (∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b) →
      25 ≤ L.length → L.length % 2 = 1 → (∀ c, 8 ≤ L.count c) → eval L ^ 2 ≠ 1 := by
  rw [faithful_iff_cyclic_odd_reflection_square]
  constructor
  · intro h L hr hc hl hp _
    exact h L hr hc (by omega) hp
  · intro h L hr hc hl hp he
    have hk := odd_square_count L hr hc hp he
    apply h L hr hc _ hp hk he
    have := totals L
    have := hk none
    have := hk (some true)
    have := hk (some false)
    omega

end
end Burau4.TurnCollection
