import Proofs.CompassSlotCriterion

/-! A shortest corner zero, chosen lexicographically last, avoids
all nontrivial line transports between two triples in either orientation. -/
namespace Burau4.Compass.OpenSlot
noncomputable section

def Clear (w : List Bool) : Prop :=
  ∀ l m r d, w = l ++ cube true ++ m ++ cube d ++ r →
    (d = false ∨ false ∈ m) → ¬ Carries m d

def Extreme (w : List Bool) : Prop :=
  (∀ z : List Bool, pencil z 0 0 = 0 → w.length = z.length → ¬ w < z) ∨
  (∀ z : List Bool, pencil z 0 0 = 0 → w.length = z.length → ¬ z < w)

private theorem before (m r : List Bool) (h : false ∈ m) :
    m ++ (cube true ++ r) < cube true ++ (m ++ r) := by
  induction m with
  | nil => simp at h
  | cons d m ih =>
    cases d
    · exact List.Lex.rel (by decide : false < true)
    · exact List.Lex.cons (ih (by simpa using h))

private theorem move (l m r : List Bool) (h : false ∈ m) :
    l ++ m ++ cube true ++ r < l ++ cube true ++ m ++ r := by
  simp only [List.append_assoc]
  exact List.Lex.append_left _ (before m r h) l

private theorem slide (l m r : List Bool) (h : Carries m true) :
    pencil (l ++ m ++ cube true ++ r) = pencil (l ++ cube true ++ m ++ r) := by
  rw [List.append_assoc l m,List.append_assoc l (cube true),pencil_append _ r,pencil_append _ r,
    pencil_append l,pencil_append l,h.slide]

theorem clear {w : List Bool} (hw : pencil w 0 0 = 0) (hm : ShortestCorner w)
    (ht : Extreme w) : Clear w := by
  rintro l m r d rfl hg hc
  cases d
  · have hh : pencil (l ++ cube true ++ m ++ cube false ++ r) =
        (Polynomial.X^3 : Polynomial ℤ) • pencil (l ++ m ++ r) := by
      rw [List.append_assoc l,List.append_assoc l,pencil_append,pencil_append l,hc.erase]
      simp only [pencil_append,mul_smul_comm,smul_mul_assoc]
    rw [hh,Matrix.smul_apply,smul_eq_mul] at hw
    have := hm _ ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero))
    simp [cube] at this
    omega
  · have hq := hg.resolve_left (by decide)
    rcases ht with h|h
    · apply h _ (by rw [← slide (l ++ cube true) m r hc]; exact hw)
        (by simp; omega) (move (l ++ cube true) m r hq)
    · rw [List.append_assoc (l ++ cube true ++ m)] at hw h
      exact h _ (by rw [slide l m (cube true ++ r) hc]; exact hw)
        (by simp; omega) (move l m (cube true ++ r) hq)


theorem Clear.unique {l m r : List Bool} {d : Bool} {i j a b : ℕ}
    (ht : Clear (word l m r d i j)) (hi : 0 < i) (hj : 0 < j) (hg : d = false ∨ false ∈ m)
    (hw : pencil (word l m r d i j) 0 0 = 0)
    (hz : pencil (word l m r d a b) 0 0 = 0) : i = a ∧ j = b := by
  apply (unique_or_all hw).resolve_right _ _ _ hz
  intro hf
  apply ht (l ++ List.replicate (6*i-3) true) m (List.replicate (6*j-3) d ++ r) d _ hg
    hf.1.carries
  simp only [word,extra,cube,← List.append_assoc]
  simp only [List.append_assoc,← List.replicate_add]
  simp [show 6*i-3+3 = 6*i by omega,show 3+(6*j-3) = 6*j by omega]

private theorem flip_lt {w r : List Bool} (hl : w.length = r.length) (h : w < r) :
    flip r < flip w := by
  induction w generalizing r with
  | nil => have hr := List.eq_nil_of_length_eq_zero hl.symm; subst r; exact (lt_irrefl _ h).elim
  | cons d w ih =>
    cases r with
    | nil => simp at hl
    | cons e r =>
      cases (List.lt_iff_lex_lt _ _).mp h with
      | rel h => exact List.Lex.rel (show (!e) < (!d) by revert h; cases d <;> cases e <;> decide)
      | cons h => exact List.Lex.cons (ih (by simpa using hl) h)

theorem Extreme.flip_dir {w : List Bool} (h : Extreme w) : Extreme (flip w) := by
  have inv : flip (flip w) = w := by simp [flip,Function.comp_def]
  rcases h with h|h
  · right
    intro z hz hl he
    have := flip_lt hl.symm he
    rw [inv] at this
    exact h _ ((flip_corner z).mpr hz) (by simpa [flip] using hl) this
  · left
    intro z hz hl he
    have := flip_lt hl he
    rw [inv] at this
    exact h _ ((flip_corner z).mpr hz) (by simpa [flip] using hl) this

end
end Burau4.Compass.OpenSlot
