import Proofs.CompassPatterns

/-! A zero plane product requires a local obstruction. A block
with two Q steps modulo three must have a positive Q run on at
least one side, with only one P in between. -/
namespace Burau4.Compass
open Matrix
noncomputable section

def Safe (n m : ℕ) : Prop :=
  (m % 3 = 2 → n = 0) ∧ (n % 3 = 2 → m % 3 ≠ 1)

def spells (l : List ℕ) : List Bool := l.flatMap block

def Live (l : List ℕ) (v : Fin 2 → ℤ) : Prop :=
  v 0 ≠ 0 ∧ ((∀ n ∈ l.head?, n % 3 ≠ 1) → v 1 ≠ 0)

private theorem other (n : ℕ) (h : n % 3 ≠ 2) {v : Fin 2 → ℤ} (hv : v 0 ≠ 0) (l : List ℕ) :
    Live (n::l) (singleM (kind n) *ᵥ v) := by
  by_cases hn : n % 3 = 1
  · have hh : kind n = 1 := by rw [kind,ite_eq_right (show n ≠ 0 by omega),ite_eq_left hn]
    rw [hh]
    exact ⟨by simpa [singleM,Matrix.mulVec,dotProduct] using hv,fun e => (e n rfl hn).elim⟩
  · have he : singleM (kind n) = singleM 0 := by
      unfold kind
      split_ifs <;> rfl
    rw [he]
    simp [Live,singleM,Matrix.mulVec,dotProduct,hv]

private theorem pair_live (n m : ℕ) (l : List ℕ) {v : Fin 2 → ℤ} (hv : v 1 ≠ 0) :
    Live (n::m::l) (pairM 0 *ᵥ v) := by
  simp [Live,pairM,Matrix.mulVec,dotProduct,hv]

private theorem add_single {n : ℕ} {l : List ℕ} (h : n % 3 ≠ 2)
    (ih : ∃ t, encodeTiles t = spells l ∧ Live l (result t *ᵥ axis)) :
    ∃ t, encodeTiles t = spells (n::l) ∧ Live (n::l) (result t *ᵥ axis) := by
  obtain ⟨t,ht,he⟩ := ih
  refine ⟨.one n :: t,?_,?_⟩
  · change block n ++ encodeTiles t = block n ++ spells l
    rw [ht]
  · change Live _ ((singleM (kind n) * result t) *ᵥ axis)
    rw [← mulVec_mulVec]
    exact other n h he.1 l

theorem safe_leading (l : List ℕ) (h : l.IsChain Safe)
    (hh : ∀ n ∈ l.head?, n % 3 ≠ 2) :
    ∃ t, encodeTiles t = spells l ∧ Live l (result t *ᵥ axis) := by
  induction l using List.twoStepInduction with
  | nil => exact ⟨[],rfl,by simp [result,Live,axis]⟩
  | singleton n => exact add_single (hh n rfl) ⟨[],rfl,by simp [result,Live,axis]⟩
  | cons_cons n m l ih ih' =>
    by_cases hm : m % 3 = 2
    · have he := (List.isChain_cons_cons.mp h).1.1 hm
      have hw : ∀ j ∈ l.head?, j % 3 ≠ 2 := by
        intro j hj hj'
        have ht := (h.tail.rel_head? hj).1 hj'
        omega
      obtain ⟨t,ht,hl⟩ := ih h.tail.tail hw
      have hv : (result t *ᵥ axis) 1 ≠ 0 := hl.2 fun j hj => (h.tail.rel_head? hj).2 hm
      subst n
      refine ⟨.two 0 (m/3) :: t,?_,?_⟩
      · change (block 0 ++ block (3*(m/3)+2)) ++ encodeTiles t = block 0 ++ (block m ++ spells l)
        rw [ht,List.append_assoc,show 3*(m/3)+2 = m by omega]
      · change Live _ ((pairM 0 * result t) *ᵥ axis)
        rw [← mulVec_mulVec]
        exact pair_live _ _ _ hv
    · exact add_single (hh n rfl) (ih' m h.tail (by simpa using hm))


theorem unsafe_double {l : List ℕ} (h : Square (spells l))
    (hh : ∀ n ∈ l.head?, n % 3 ≠ 2) : ¬ (l++l).IsChain Safe := by
  intro hc
  have hn : l ≠ [] := by
    intro e
    have := h.nonempty
    simp [e,spells] at this
  have hu : ∀ n ∈ (l++l).head?, n % 3 ≠ 2 := by
    cases l with
    | nil => contradiction
    | cons => exact hh
  obtain ⟨b,hb,hv⟩ := safe_leading (l++l) hc hu
  have ha := drops_bound b
  have he : encodeTiles b = spells l ++ spells l := by simp [hb,spells]
  rw [he,List.length_append] at ha
  have ht := h.closed
  have hp := h.nonempty
  have hm : drops b < high (spells l) * 2 := by
    unfold Closed at ht
    unfold high
    omega
  have hz := (realizes_tiles b).zero hm (by rw [he,pencil_append,← pow_two,h.eq])
  exact hv.1 (by rw [hz,zero_mulVec]; rfl)

end
end Burau4.Compass
