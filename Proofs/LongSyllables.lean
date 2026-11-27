import Proofs.FoldGenerators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Linarith

/-! At t = −10, all alternating words in a and b with syllables of length
at least three move a common point. Four projective cones in the eigenbases
of a and b give uniform control for all lengths and all signs. The proof
adapts the companion project's `Burau4/LongSyllables.lean` to the challenge's
inverted pair of generators. -/
namespace Burau4.LongSyllables

private abbrev F := FreeGroup Bool
private abbrev V := Fin 3 → ℚ
private abbrev P := ℚ × ℚ × ℚ
private def q : ℚˣ := ⟨10, 1 / 10, by norm_num, by norm_num⟩

private noncomputable def atTen : Braid →* (Matrix (Fin 3) (Fin 3) ℚ)ˣ :=
  let ev := LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-q)
  (Matrix.GeneralLinearGroup.map ev).comp rho

private noncomputable abbrev rep := atTen.comp foldFree
noncomputable def act (w : F) (v : V) : V := (rep w).val.mulVec v

theorem act_mul (w u : F) (v : V) : act (w*u) v = act w (act u v) := by
  simp [act, Matrix.mulVec_mulVec]

private def frame : Bool → V → P
  | false, v => (v 0 + v 1/9, v 1, v 2 - 10*v 1/9)
  | true, v => (100*v 0 + v 1 - v 2, -1010*v 0 - 101*v 1 + 101*v 2,
    100*v 0 + 10*v 1 - 100*v 2)

private def step : Bool → P → P
  | true, (x,y,z) => (10*x,y,z/10)
  | false, (x,y,z) => (x/10,y,10*z)

private def stepThree : Bool → P → P
  | true, (x,y,z) => (1000*x,y,z/1000)
  | false, (x,y,z) => (x/1000,y,1000*z)

private def other : Bool → P → P
  | false, (x,y,z) => (100*x-101*y/9-z, -1010*x+1111*y/9+101*z, 100*x-1010*y/9-100*z)
  | true, (x,y,z) => (-(x+y+z)/810, -x/9-11*y/909-z/90, (100*x+10*y+z)/810)

private theorem frame_other (i : Bool) (v : V) : frame (!i) v = other i (frame i v) := by
  cases i <;> simp [frame,other] <;> (repeat' apply And.intro) <;> ring

private theorem frame_forward (i : Bool) (v : V) :
    frame i (act (FreeGroup.of i) v) = step false (frame i v) := by
  let ev := LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-q)
  have ht : ev t = -10 := by simp [ev,t,q,LaurentPolynomial.eval₂_T]
  have hu : ev (LaurentPolynomial.T (-1)) = -1/10 := by
    simp [ev,LaurentPolynomial.eval₂_T]; norm_num [q]
  have hu₂ : ev (LaurentPolynomial.T (-2)) = 1 / 100 := by
    simp [ev, LaurentPolynomial.eval₂_T]; norm_num [q]
  have h : act (FreeGroup.of i) v = ((foldMatrix i).map ev).mulVec v := by
    change ((rho (foldFree (FreeGroup.of i))).val.map ev).mulVec v = _
    rw [rho_foldFree_of]
  rw [h]
  cases i <;> simp [frame,step,foldMatrix,ht,hu,hu₂,Matrix.mulVec,Matrix.map_apply,dotProduct,
    Fin.sum_univ_three] <;> (repeat' apply And.intro) <;> ring

/-- The sign is taken in the eigenframes: true expands the first coordinate.
The challenge basis uses the inverses of the generators in those frames. -/
def letter (i s : Bool) : F := if s then (FreeGroup.of i)⁻¹ else FreeGroup.of i

private theorem frame_step (i s : Bool) (v : V) :
    frame i (act (letter i s) v) = step s (frame i v) := by
  cases s with
  | false => exact frame_forward i v
  | true =>
    have h := frame_forward i (act (FreeGroup.of i)⁻¹ v)
    rw [← act_mul, mul_inv_cancel] at h
    have hh := congrArg (step true) h
    have cancel (p : P) : step true (step false p) = p := by
      obtain ⟨x,y,z⟩ := p
      simp [step]; ring
    rw [cancel] at hh
    simpa [letter,act] using hh.symm

private theorem frame_three (i s : Bool) (v : V) :
    frame i (act ((letter i s)^3) v) = stepThree s (frame i v) := by
  rw [pow_succ, pow_two, act_mul, act_mul, frame_step, frame_step, frame_step]
  obtain ⟨x,y,z⟩ := frame i v
  cases s <;> simp [step,stepThree] <;> (repeat' apply And.intro) <;> ring

private def neg (p : P) : P := (-p.1,-p.2.1,-p.2.2)

/-- A box of slopes in the affine chart of the attracting eigenvector. -/
private def oriented : Bool → P → Prop
  | true, (x,y,z) => 0 < x ∧ -x ≤ 5*y ∧ 5*y ≤ x ∧ -x ≤ 5000*z ∧ 5000*z ≤ x
  | false, (x,y,z) => 0 < z ∧ -z ≤ 50*y ∧ 50*y ≤ z ∧ -z ≤ 500000*x ∧ 500000*x ≤ z

private def sector (s : Bool) (p : P) : Prop := oriented s p ∨ oriented s (neg p)

private theorem sector_step (s : Bool) (p : P) (h : sector s p) : sector s (step s p) := by
  obtain ⟨x,y,z⟩ := p
  cases s <;> simp only [sector,step,oriented,neg] at * <;>
    rcases h with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ <;>
    first | left; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          | right; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 2000000 in
private theorem cross (i s u : Bool) (p : P) (h : sector u p) :
    sector s (stepThree s (other i p)) := by
  obtain ⟨x,y,z⟩ := p
  cases i <;> cases s <;> cases u <;> simp only [sector,stepThree,oriented,neg,other] at * <;>
    rcases h with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ <;>
    first | left; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          | right; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

private def seed : V := ![0,1,0]
private theorem seed_out (i s : Bool) : ¬ sector s (frame i seed) := by
  cases i <;> cases s <;> norm_num [seed,frame,sector,oriented,neg,Matrix.cons_val_two]

private theorem seed_in (i s : Bool) : sector s (stepThree s (frame i seed)) := by
  cases i <;> cases s <;> norm_num [seed,frame,sector,oriented,neg,stepThree,Matrix.cons_val_two]

/-- A run of at least three copies of one signed folding generator. -/
structure Run where
  generator : Bool
  positive : Bool
  extra : ℕ

/-- The free word represented by one run. -/
def Run.word (r : Run) : FreeGroup Bool := (letter r.generator r.positive)^(r.extra+3)

private theorem run_sector (r : Run) (v : V)
    (h : sector r.positive (stepThree r.positive (frame r.generator v))) :
    sector r.positive (frame r.generator (act r.word v)) := by
  obtain ⟨i,s,n⟩ := r
  induction n with
  | zero => simpa only [Run.word, Nat.zero_add, frame_three] using h
  | succ n ih =>
    change sector s (frame i (act ((letter i s)^((n+3)+1)) v))
    rw [pow_succ',act_mul,frame_step]
    exact sector_step _ _ (ih h)

/-- Concatenate a list of runs in word order. -/
def word (l : List Run) : FreeGroup Bool := (l.map Run.word).prod

/-- Two successive runs can meet without cancellation exactly when a shared
folding generator occurs with the same sign. -/
def compatible (x y : Run) : Prop := x.generator = y.generator → x.positive = y.positive

private theorem step_three_preserves (s : Bool) (p : P) (h : sector s p) :
    sector s (stepThree s p) := by
  have he : step s (step s (step s p)) = stepThree s p := by
    obtain ⟨x,y,z⟩ := p
    cases s <;> simp [step,stepThree] <;> (repeat' apply And.intro) <;> ring
  rw [← he]
  exact sector_step _ _ (sector_step _ _ (sector_step _ _ h))

private theorem word_sector (r : Run) (l : List Run)
    (h : (r::l).IsChain compatible) :
    sector r.positive (frame r.generator (act (word (r::l)) seed)) := by
  induction l generalizing r with
  | nil =>
    simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact run_sector r seed (seed_in ..)
  | cons p l ih =>
    obtain ⟨hrp,hl⟩ := List.isChain_cons_cons.mp h
    change sector _ (frame _ (act (r.word * word (p::l)) seed))
    rw [act_mul]
    apply run_sector
    by_cases he : r.generator = p.generator
    · rw [he,hrp he]
      exact step_three_preserves _ _ (ih p hl)
    · have hop : r.generator = !p.generator := by
        cases h₁ : r.generator <;> cases h₂ : p.generator <;> simp_all
      rw [hop,frame_other]
      exact cross _ _ _ _ (ih p hl)

/-- Every nonempty concatenation of runs of length at least three, with no
cancellation between runs, has nonidentity integral Burau matrix. -/
theorem detected (r : Run) (l : List Run)
    (h : (r::l).IsChain compatible) :
    rho (foldFree (word (r::l))) ≠ 1 := by
  intro hz
  have moved := word_sector r l h
  have hid : rep (word (r::l)) = 1 := by simp [rep,atTen,hz]
  have he : act (word (r::l)) seed = seed := by simp [act,hid]
  exact seed_out _ _ (he ▸ moved)

/-- Substitute a fixed positive power of magnitude at least three for each
folding generator. -/
def powers (k : Bool → ℕ) : F →* F := FreeGroup.lift fun i => (FreeGroup.of i)^(k i + 3)

private def expand (k : Bool → ℕ) (x : Bool × Bool) : Run := ⟨x.1,!x.2,k x.1⟩

private theorem expand_eq (k : Bool → ℕ) (l : List (Bool × Bool)) :
    powers k (FreeGroup.mk l) = word (l.map (expand k)) := by
  simp only [powers, FreeGroup.lift_mk, word, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨i,s⟩ _
  cases s <;> simp [expand,Run.word,letter]

/-- The two matrices a^m and b^n freely generate for all m,n ≥ 3. -/
theorem powers_injective (k : Bool → ℕ) :
    Function.Injective ((rho.comp foldFree).comp (powers k)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro w hw
  change rho (foldFree (powers k w)) = 1 at hw
  change w = 1
  have hr := FreeGroup.isReduced_toWord (x := w)
  rw [← FreeGroup.mk_toWord (x := w),expand_eq] at hw
  cases he : w.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.mp he
  | cons x l =>
    rw [he] at hr hw
    apply False.elim
    apply detected (expand k x) (l.map (expand k)) _ hw
    change ((x::l).map (expand k)).IsChain compatible
    rw [List.isChain_map]
    exact hr.imp (fun _ _ h e => congrArg Bool.not (h e))

/-- The projective sector contracting toward the indicated signed generator's eigenline. -/
def domain (i s : Bool) : Set (Fin 3 → ℚ) := {v | sector s (frame i v)}

/-- A vector on the attracting eigenline in each of the four directions. -/
def pole : Bool → Bool → (Fin 3 → ℚ)
  | false, true => ![1,0,0]
  | false, false => ![0,0,1]
  | true, true => ![1,-10,0]
  | true, false => ![0,1,1]

theorem pole_mem (i s : Bool) : pole i s ∈ domain i s := by
  cases i <;> cases s <;>
    norm_num [pole,domain,sector,oriented,frame,neg,Matrix.cons_val_two]

theorem pole_out (i s u : Bool) : pole i s ∉ domain (!i) u := by
  cases i <;> cases s <;> cases u <;>
    norm_num [pole,domain,sector,oriented,frame,neg,Matrix.cons_val_two]

/-- Sectors attached to different folding generators are disjoint. -/
theorem domain_disjoint (i s u : Bool) : Disjoint (domain i s) (domain (!i) u) := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  change sector s (frame i v) at hv
  change sector u (frame (!i) v) at hw
  rw [frame_other] at hw
  generalize frame i v = p at hv hw
  obtain ⟨x,y,z⟩ := p
  cases i <;> cases s <;> cases u <;> simp only [sector,oriented,other,neg] at hv hw <;>
    rcases hv with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ <;>
    rcases hw with ⟨k1,k2,k3,k4,k5⟩ | ⟨k1,k2,k3,k4,k5⟩ <;> linarith

theorem domain_run (i s : Bool) (n : ℕ) (v : Fin 3 → ℚ) (h : v ∈ domain i s) :
    act ((letter i s)^n) v ∈ domain i s := by
  induction n with
  | zero => simpa [act] using h
  | succ n ih =>
    rw [pow_succ',act_mul]
    change sector s (frame i (act (letter i s) _))
    rw [frame_step]
    exact sector_step _ _ ih

/-- The square of the next generator suffices on these four oriented turns. -/
def squareTurn (fromGenerator fromSign toSign : Bool) : Prop :=
  if fromGenerator then fromSign ≠ toSign else fromSign = toSign

set_option maxHeartbeats 1000000 in
private theorem cross_two (i s u : Bool) (hdir : squareTurn i u s) (p : P) (h : sector u p) :
    sector s (step s (step s (other i p))) := by
  obtain ⟨x,y,z⟩ := p
  cases i <;> cases s <;> cases u <;> simp [squareTurn] at hdir <;>
    simp only [sector,step,oriented,neg,other] at * <;>
    rcases h with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩ <;>
    first | left; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          | right; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- A cube always crosses to the new sector. A square crosses on an oriented turn. -/
theorem domain_cross (i s u : Bool) (n : ℕ) (v : Fin 3 → ℚ) (h : v ∈ domain i u)
    (ok : 3 ≤ n ∨ n = 2 ∧ squareTurn i u s) :
    act ((letter (!i) s)^n) v ∈ domain (!i) s := by
  rcases ok with hn | ⟨rfl,ht⟩
  · let r : Run := ⟨!i,s,n-3⟩
    have eq : r.word = (letter (!i) s)^n := by
      change (letter (!i) s)^(n-3+3) = _
      rw [Nat.sub_add_cancel hn]
    rw [←eq]
    apply run_sector r
    change sector s (stepThree s (frame (!i) v))
    rw [frame_other]
    exact cross i s u _ h
  · change sector s (frame (!i) (act ((letter (!i) s)^2) v))
    rw [pow_two,act_mul,frame_step,frame_step,frame_other]
    exact cross_two _ _ _ ht _ h

/-- The oriented-turn predicate is exact for a square mapping an entire one
of these four sectors into the next sector. On the other turns even the
attracting eigenline of the starting sector misses the target sector. -/
theorem square_cross_iff (i s u : Bool) :
    (∀ v ∈ domain i u, act ((letter (!i) s)^2) v ∈ domain (!i) s) ↔ squareTurn i u s := by
  refine ⟨fun h => ?_,fun ok v hv => domain_cross _ _ _ _ _ hv (Or.inr ⟨rfl,ok⟩)⟩
  have hz := h (pole i u) (pole_mem i u)
  change sector s (frame (!i) (act ((letter (!i) s)^2) (pole i u))) at hz
  rw [pow_two,act_mul,frame_step,frame_step,frame_other] at hz
  cases i <;> cases s <;> cases u <;>
    simp [squareTurn] <;> norm_num [sector,step,other,frame,pole,oriented,neg,Matrix.cons_val_two] at hz

theorem act_of_matrix_one {w : FreeGroup Bool} (h : rho (foldFree w) = 1) (v : Fin 3 → ℚ) :
    act w v = v := by
  have hid : rep w = 1 := by simp [rep,atTen,h]
  simp [act,hid]

end Burau4.LongSyllables
