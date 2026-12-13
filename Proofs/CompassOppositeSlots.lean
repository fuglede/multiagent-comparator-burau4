import Proofs.CompassCanonical

/-! A P slot and a Q slot. Inserting six Q steps translates the
moment by six and leaves the other three coordinates unchanged. -/
namespace Burau4.Compass
noncomputable section

def shiftLast (n : ℤ) (s : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (s.1,s.2.1,s.2.2.1,s.2.2.2+n)

theorem scan_six_q (r : List Bool) :
    scanMoment (false::false::false::false::false::false::r) = shiftLast 6 (scanMoment r) := by
  let f : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun s =>
    (2-s.2.1,-s.2.2.1,-s.1,s.2.2.2-s.2.2.1)
  have he (l : List Bool) : scanMoment (false::l) = f (scanMoment l) := by
    rw [scanMoment]
    obtain ⟨a,b,c,m⟩ := scanMoment l
    rfl
  simp only [he]
  generalize scanMoment r = v
  obtain ⟨a,b,c,m⟩ := v
  simp [f,shiftLast]
  ring

theorem shift_prefix (l r s : List Bool) (n : ℤ)
    (h : scanMoment r = shiftLast n (scanMoment s)) :
    scanMoment (l++r) = shiftLast n (scanMoment (l++s)) := by
  induction l with
  | nil => exact h
  | cons d l ih =>
    simp only [List.cons_append,scanMoment,ih]
    generalize scanMoment (l++s) = v
    obtain ⟨a,b,c,m⟩ := v
    cases d <;> simp [shiftLast]
    ring

theorem scan_q_extra (r : List Bool) (j : ℕ) :
    scanMoment (List.replicate (6*j) false ++ r) = shiftLast (6*j) (scanMoment r) := by
  induction j with
  | zero => simp [shiftLast]
  | succ j ih =>
    rw [Nat.mul_succ,add_comm,← List.replicate_append_replicate,List.append_assoc]
    rw [show scanMoment (List.replicate 6 false ++ (List.replicate (6*j) false ++ r)) =
        shiftLast 6 (scanMoment (List.replicate (6*j) false ++ r)) from scan_six_q _,ih]
    simp [shiftLast]
    ring

def crossWord (l r : List Bool) (i j : ℕ) :=
  extra i ++ (l ++ (List.replicate (6*j) false ++ r))

theorem cross_moment (l r : List Bool) (i j : ℕ) :
    moment (crossWord l r i j) = moment (l++r) + 6*j := by
  have he := shift_prefix l _ _ _ (scan_q_extra r j)
  rw [crossWord,show moment (extra i ++ (l ++ (List.replicate (6*j) false ++ r))) =
      moment (l ++ (List.replicate (6*j) false ++ r)) from moment_insert [] _ _]
  simpa only [shiftLast,scanMoment_spec] using congrArg (fun s => s.2.2.2) he

theorem cross_high (l r : List Bool) (i j : ℕ) :
    high (crossWord l r i j) = high (l++r) + 4*i + 2*j := by
  simp [crossWord,extra,high,List.count_replicate]
  omega

theorem Square.cross_difference {l r : List Bool} {i j : ℕ}
    (h : Square (crossWord l r i j)) :
    moment (l++r) = (high (l++r) : ℤ) + 4*((i : ℤ)-j) + 1 := by
  have he := Square.moment_eq (r := crossWord l r i j) (n := 0) h
  rw [List.replicate_zero,List.nil_append,cross_moment,cross_high] at he
  omega

end
end Burau4.Compass
