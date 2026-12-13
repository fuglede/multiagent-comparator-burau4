import Proofs.CompassCommonBound

/-! Replace each run by its remainder modulo a common chunk
length. This works on arbitrary templates, including split runs. -/
namespace Burau4.Compass.Ray
noncomputable section

def remRuns (s : ℕ) (l : Runs) := writeRuns (l.map fun p => (p.1,p.2%s))

def plan (s : ℕ) (l : Runs) := l.flatMap fun p =>
  Cmd.grow p.1 (p.2/s) :: List.replicate (p.2%s) (.fixed p.1)

theorem plan_cons (s : ℕ) (p : Bool × ℕ) (l : Runs) :
    plan s (p::l) = .grow p.1 (p.2/s) ::
      (List.replicate (p.2%s) (.fixed p.1) ++ plan s l) := rfl

theorem rem_cons (s : ℕ) (p : Bool × ℕ) (l : Runs) :
    remRuns s (p::l) = List.replicate (p.2%s) p.1 ++ remRuns s l := rfl

theorem plan_base (s : ℕ) (l : Runs) : word 0 (plan s l) = remRuns s l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [plan_cons,word,word_append,fixed_word,ih,rem_cons]
    simp

theorem short_append (k : ℕ) (l r : List Cmd) :
    shortWord k (l++r) = shortWord k l ++ shortWord k r := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> simp [shortWord,ih]

theorem short_fixed (k n : ℕ) (d : Bool) :
    shortWord k (List.replicate n (.fixed d)) = List.replicate n d := by
  induction n <;> simp [List.replicate_succ,shortWord, *]

theorem plan_short (k : ℕ) (l : Runs) :
    shortWord k (plan (3*k) l) = writeRuns l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [plan_cons,shortWord,short_append,short_fixed,ih,← List.append_assoc,
      List.replicate_append_replicate,← mul_assoc,Nat.div_add_mod,write_cons]

theorem plan_word (k : ℕ) (l : Runs) : word k (plan (6*k) l) = writeRuns l := by
  rw [← short_even,show 6*k = 3*(2*k) by omega,plan_short]

theorem rem_length {s : ℕ} (hs : 0 < s) (l : Runs) :
    (remRuns s l).length ≤ (writeRuns l).length ∧
    ((writeRuns l).length ≤ (remRuns s l).length → ∀ p ∈ l, p.2 < s) := by
  induction l with
  | nil => simp [remRuns,writeRuns]
  | cons p l ih =>
    rw [rem_cons,write_cons,List.length_append,List.length_append,List.length_replicate,
      List.length_replicate]
    have := Nat.mod_le p.2 s
    refine ⟨by omega,fun he q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl|hq
    · have := Nat.mod_lt q.2 hs
      omega
    · exact ih.2 (by omega) _ hq

variable {l : Runs} {k : ℕ}

theorem corner_rem (hw : (remRuns (3*k) l).length + 2 < 3*k)
    (hz : pencil (writeRuns l) 0 0 = 0) : pencil (remRuns (3*k) l) 0 0 = 0 := by
  rw [← plan_base] at hw ⊢
  exact common_entry hw _ _ (by rwa [plan_short])

theorem square_rem (hw : (remRuns (6*k) l).length + 1 < 3*k)
    (h : Square (writeRuns l)) (ho : (writeRuns l).length % 2 = 1) :
    Square (remRuns (6*k) l) ∧ (remRuns (6*k) l).length % 2 = 1 := by
  rw [← plan_base] at hw ⊢
  exact common_square hw (by rwa [plan_word]) (by rwa [plan_word])

end
end Burau4.Compass.Ray
