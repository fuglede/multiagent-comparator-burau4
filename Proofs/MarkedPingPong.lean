import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! Marked stabilizers and orbit separation for a signed ping-pong action. -/
namespace Burau4.MarkedPingPong

variable {I G V : Type*} [Group G] [MulAction G V]

/-- The value of a signed letter, with the free-word convention that true
uses the generator. -/
def signed (g : I → G) (l : I × Bool) : G := cond l.2 (g l.1) (g l.1)⁻¹

def opposite (l : I × Bool) : I × Bool := (l.1, !l.2)

@[simp] theorem signed_opposite (g : I → G) (l : I × Bool) :
    signed g (opposite l) = (signed g l)⁻¹ := by
  rcases l with ⟨i, a⟩
  cases a <;> simp [signed, opposite]

/-- Disjoint signed domains and invariant marked subsets of each pair of
domains. Markers can be entire rays when the action is linear. -/
structure Data (g : I → G) (domain : I × Bool → Set V) (mark : I → Set V) : Prop where
  disjoint : Pairwise (fun a b => Disjoint (domain a) (domain b))
  step : ∀ a v, v ∉ domain (opposite a) → signed g a • v ∈ domain a
  marked : ∀ i, mark i ⊆ domain (i, false) ∪ domain (i, true)
  preserve : ∀ i s v, v ∈ mark i → signed g (i,s) • v ∈ mark i

variable {g : I → G} {domain : I × Bool → Set V} {mark : I → Set V}
namespace Data

variable (h : Data g domain mark)
include h

private theorem mark_outside {i : I} {a : I × Bool} {v : V}
    (hv : v ∈ mark i) (hia : i ≠ a.1) : v ∉ domain a := by
  intro ha
  rcases h.marked i hv with hm | hm
  · exact Set.disjoint_left.mp (h.disjoint (fun e => hia (congrArg Prod.fst e))) hm ha
  · exact Set.disjoint_left.mp (h.disjoint (fun e => hia (congrArg Prod.fst e))) hm ha

private theorem marks_eq {i j : I} {v : V} (hi : v ∈ mark i) (hj : v ∈ mark j) : i = j := by
  by_contra hij
  rcases h.marked j hj with hj | hj
  · exact h.mark_outside hi (a := (j,false)) hij hj
  · exact h.mark_outside hi (a := (j,true)) hij hj

omit h in
private theorem act_cons (a : I × Bool) (l : List (I × Bool)) (v : V) :
    FreeGroup.lift g (FreeGroup.mk (a :: l)) • v =
      signed g a • (FreeGroup.lift g (FreeGroup.mk l) • v) := by
  simp [FreeGroup.lift_mk, signed, mul_smul]

private theorem act_pure {i : I} {v : V} (hv : v ∈ mark i) (l : List (I × Bool))
    (hl : ∀ a ∈ l, a.1 = i) : FreeGroup.lift g (FreeGroup.mk l) • v ∈ mark i := by
  induction l with
  | nil => simpa [FreeGroup.lift_mk] using hv
  | cons a l ih =>
    rw [act_cons]
    obtain ⟨j,s⟩ := a
    have e : j = i := hl (j,s) (List.mem_cons_self ..)
    subst j
    exact h.preserve i s _ (ih fun a ha => hl a (List.mem_cons_of_mem _ ha))

private theorem mixed_pure_tail {i : I} {v : V} (hv : v ∈ mark i)
    {a : I × Bool} {l : List (I × Bool)}
    (hl : ∀ b ∈ l, b.1 = i) (hm : ¬ ∀ b ∈ a :: l, b.1 = i) :
    FreeGroup.lift g (FreeGroup.mk (a :: l)) • v ∈ domain a := by
  have hai : i ≠ a.1 := by
    intro he
    apply hm
    simpa only [List.forall_mem_cons] using And.intro he.symm hl
  rw [act_cons]
  exact h.step a _ (h.mark_outside (h.act_pure hv l hl) hai)

private theorem act_mixed {i : I} {v : V} (hv : v ∈ mark i)
    (l : List (I × Bool)) (a : I × Bool) (hr : FreeGroup.IsReduced (a :: l))
    (hm : ¬ ∀ b ∈ a :: l, b.1 = i) : FreeGroup.lift g (FreeGroup.mk (a :: l)) • v ∈ domain a := by
  classical
  induction l generalizing a with
  | nil => exact h.mixed_pure_tail hv (by simp) hm
  | cons b l ih =>
    by_cases hl : ∀ c ∈ b :: l, c.1 = i
    · exact h.mixed_pure_tail hv hl hm
    · have hab := FreeGroup.isReduced_cons_cons.mp hr
      rw [act_cons]
      apply h.step
      have hb := ih b hab.2 hl
      have hne : b ≠ opposite a := by
        intro he
        subst b
        have he' := hab.1 rfl
        obtain ⟨_,s⟩ := a
        cases s <;> simp [opposite] at he'
      exact fun ho => Set.disjoint_left.mp (h.disjoint hne) hb ho

private theorem act_mem_mark_only_pure {i j : I} {v : V} (hv : v ∈ mark i)
    (l : List (I × Bool)) (hr : FreeGroup.IsReduced l)
    (ha : FreeGroup.lift g (FreeGroup.mk l) • v ∈ mark j) :
    i = j ∧ ∀ a ∈ l, a.1 = i := by
  classical
  induction l with
  | nil => exact ⟨h.marks_eq hv (by simpa [FreeGroup.lift_mk] using ha), by simp⟩
  | cons a l ih =>
    by_cases haj : a.1 = j
    · have hr' : FreeGroup.IsReduced l := by
        cases l with
        | nil => exact FreeGroup.IsReduced.nil
        | cons b l => exact (FreeGroup.isReduced_cons_cons.mp hr).2
      rw [act_cons] at ha
      have hback : signed g (opposite a) • (signed g a • (FreeGroup.lift g (FreeGroup.mk l) • v)) ∈
          mark j := by
        simpa [opposite, haj] using
          h.preserve j (!a.2) (signed g a • (FreeGroup.lift g (FreeGroup.mk l) • v)) ha
      have hp := ih hr' (by simpa only [signed_opposite, inv_smul_smul] using hback)
      exact ⟨hp.1, List.forall_mem_cons.mpr ⟨haj.trans hp.1.symm, hp.2⟩⟩
    · by_cases hl : ∀ b ∈ a :: l, b.1 = i
      · have he := h.marks_eq (h.act_pure hv _ hl) ha
        exact ⟨he, hl⟩
      · exact (h.mark_outside ha (Ne.symm haj) (h.act_mixed hv l a hr hl)).elim

omit h in
private theorem pure_word_mem_zpowers (i : I) (l : List (I × Bool))
    (hl : ∀ a ∈ l, a.1 = i) : FreeGroup.mk l ∈ Subgroup.zpowers (FreeGroup.of i) := by
  induction l with
  | nil => exact Subgroup.one_mem _
  | cons a l ih =>
    have em : FreeGroup.mk (a :: l) = FreeGroup.mk [a] * FreeGroup.mk l := rfl
    rw [em]
    apply Subgroup.mul_mem _ _ (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
    obtain ⟨j,s⟩ := a
    have e : j = i := hl (j,s) (List.mem_cons_self ..)
    subst j
    cases s
    · change (FreeGroup.of i)⁻¹ ∈ _
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers (FreeGroup.of i))
    · exact Subgroup.mem_zpowers _

/-- A free word can take a marked point into a marker exactly when both
markers have the same label and the word is a power of that generator. -/
theorem marked_orbit_iff {i j : I} {v : V} (hv : v ∈ mark i) (w : FreeGroup I) :
    FreeGroup.lift g w • v ∈ mark j ↔ i = j ∧ w ∈ Subgroup.zpowers (FreeGroup.of i) := by
  classical
  constructor
  · intro ha
    have hm := h.act_mem_mark_only_pure hv w.toWord FreeGroup.isReduced_toWord
      (by simpa only [FreeGroup.mk_toWord] using ha)
    exact ⟨hm.1, by simpa only [FreeGroup.mk_toWord] using pure_word_mem_zpowers i w.toWord hm.2⟩
  · rintro ⟨rfl, ⟨n, rfl⟩⟩
    change FreeGroup.lift g (FreeGroup.of i ^ n) • v ∈ mark i
    rw [← FreeGroup.mk_toWord (x := FreeGroup.of i ^ n)]
    apply h.act_pure hv
    intro a ha
    rw [FreeGroup.toWord_of_zpow] at ha
    exact congrArg Prod.fst (List.eq_of_mem_replicate ha)

end Data

end Burau4.MarkedPingPong
