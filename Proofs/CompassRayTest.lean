import Proofs.CompassRayCancel

/-! A purely discrete filter for families of corner zeros and
squares. The test only uses the four axis labels and integer powers. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

def flat (l : List Cmd) := cancel (axes l) = []

theorem flat_of_infinite (l : List Cmd) (i j : Fin 3)
    (h : {k | pencil (word k l) i j = 0}.Infinite) : flat l :=
  by_contra fun he => not_full l i j h (full_of_cancel he)

theorem flat_of_squares (l : List Cmd) (h : {k | Square (word k l)}.Infinite) :
    flat (l++l) := by
  apply flat_of_infinite _ 0 1
  apply h.mono
  intro k hk
  change Square (word k l) at hk
  change pencil (word k (l++l)) 0 1 = 0
  rw [word_append,pencil_append,← pow_two,hk.eq]
  simp [scalar]

theorem finite_entries {l : List Cmd} (h : ¬ flat l) (i j : Fin 3) :
    {k | pencil (word k l) i j = 0}.Finite := by
  by_contra hi
  exact h (flat_of_infinite l i j hi)

theorem finite_squares {l : List Cmd} (h : ¬ flat (l++l)) :
    {k | Square (word k l)}.Finite := by
  by_contra hi
  exact h (flat_of_squares l hi)

def program (N i j : ℕ) (l : Runs) : List Cmd :=
  l.flatMap fun p => Cmd.grow p.1 (stride N i j (p.2/6)) :: List.replicate p.2 (.fixed p.1)

theorem fixed_word (k n : ℕ) (d : Bool) :
    word k (List.replicate n (.fixed d)) = List.replicate n d := by
  induction n <;> simp [List.replicate_succ,word, *]

theorem program_word (N i j k : ℕ) (l : Runs) :
    word k (program N i j l) = writeRuns (grow N i j k l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [show program N i j (p::l) = .grow p.1 (stride N i j (p.2/6)) ::
      (List.replicate p.2 (.fixed p.1) ++ program N i j l) from rfl,word,word_append,
      fixed_word,ih,← List.append_assoc,List.replicate_append_replicate]
    rw [show grow N i j k (p::l) = (p.1,p.2 + k*(6*stride N i j (p.2/6))) ::
      grow N i j k l from rfl,write_cons,add_comm p.2,mul_left_comm k 6]


variable {N B i j : ℕ} {l : Runs}

theorem corner_family (h : Shift N B i j) (hb : SameBox N B i j l)
    (hd : 2*(l.length*(13*B)) < N)
    (hz : pencil (writeRuns l) 0 0 = 0) :
    {k | pencil (word k (program N i j l)) 0 0 = 0}.Infinite := by
  apply Set.infinite_univ.mono
  intro k hk; clear hk
  change pencil (word k (program N i j l)) 0 0 = 0
  rw [program_word]
  induction k with
  | zero => rwa [grow_zero]
  | succ k ih =>
    apply (h.grow_one k).corner (h.grow_track hb k) _ ih
    rw [show (grow N i j k l).length = l.length from List.length_map _]
    omega

theorem square_family (h : Shift N B i j) (hb : SameBox N B i j l)
    (hd : 2*(l.length*(13*B)) < N)
    (hs : Square (writeRuns l)) (ho : (writeRuns l).length % 2 = 1) :
    {k | Square (word k (program N i j l))}.Infinite := by
  apply Set.infinite_univ.mono
  intro k hk; clear hk
  change Square (word k (program N i j l))
  rw [program_word]
  suffices hh : Square (writeRuns (grow N i j k l)) ∧ (writeRuns (grow N i j k l)).length % 2 = 1 from hh.1
  induction k with
  | zero => rw [grow_zero]; exact ⟨hs,ho⟩
  | succ k ih =>
    have hg := h.grow_track hb k
    refine ⟨(h.grow_one k).square hg ?_ ih.1 ih.2,hg.data.2.trans ih.2⟩
    rw [show (grow N i j k l).length = l.length from List.length_map _]
    omega

/-- Compatible shifts need not come from the particular box
chosen by the pigeonhole argument. Each such shift gives a test. -/
theorem corner_shift (h : Shift N B i j) (hb : SameBox N B i j l)
    (hd : 2*(l.length*(13*B)) < N)
    (hz : pencil (writeRuns l) 0 0 = 0) : flat (program N i j l) :=
  flat_of_infinite _ 0 0 (corner_family h hb hd hz)

theorem square_shift (h : Shift N B i j) (hb : SameBox N B i j l)
    (hd : 2*(l.length*(13*B)) < N)
    (hs : Square (writeRuns l)) (ho : (writeRuns l).length % 2 = 1) :
    flat (program N i j l ++ program N i j l) :=
  flat_of_squares _ (square_family h hb hd hs ho)

end
end Burau4.Compass.Ray
