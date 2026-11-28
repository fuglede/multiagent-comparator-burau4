import Proofs.FoldGenerators
import Proofs.UnitSyllables
import Mathlib.Tactic.Group

/-! Transfer the signed unit-block orbit argument to words in the challenge's
free folding group. -/
namespace Burau4.CubePingPong

private abbrev Letter := Bool × Bool
private abbrev F := FreeGroup Bool
private noncomputable abbrev u : R := LaurentPolynomial.T (-1)

private theorem inverse_parameter : t * u = 1 := by
  change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = 1
  rw [← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

private noncomputable def hInv : M := !![-t, t, 0; 0, 1, 0; 0, u, -u]

private noncomputable def h : Mˣ :=
  ⟨firstMatrix, hInv,
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [firstMatrix, hInv, inverse_parameter],
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [firstMatrix, hInv, inverse_parameter]⟩

private noncomputable def turn : Mˣ :=
  ⟨quarterTurn, quarterTurnInv, quarterTurn_mul_inv, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [quarterTurn, quarterTurnInv]⟩

private noncomputable def basis : Mˣ := basisChange_isUnit.unit

private theorem val_basis : basis.val = basisChange := basisChange_isUnit.unit_spec

private noncomputable def source : F →* Mˣ :=
  (MulAut.conj basis⁻¹).toMonoidHom.comp (rho.comp foldFree)

private theorem source_gen (i : Bool) : source (FreeGroup.of i) =
    if i then turn * h * turn⁻¹ else h := by
  have changeBasis (g : Mˣ) (A : M) (hh : g.val * basisChange = basisChange * A) :
      (basis⁻¹ * g * basis).val = A := by
    change (basis⁻¹).val * g.val * basis.val = A
    rw [mul_assoc, val_basis, hh, ← val_basis, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  cases i
  · apply Units.ext
    change (basis⁻¹ * rho (foldFree (FreeGroup.of false)) * basis).val = _
    apply changeBasis
    rw [rho_foldFree_of]
    exact foldMatrix_false_change
  · apply Units.ext
    change (basis⁻¹ * rho (foldFree (FreeGroup.of true)) * basis).val = _
    rw [changeBasis _ secondMatrix (rho_foldFree_of true ▸ foldMatrix_true_change)]
    change secondMatrix = quarterTurn * firstMatrix * quarterTurnInv
    rw [quarterTurn_conj_first, mul_assoc, quarterTurn_mul_inv, mul_one]

private noncomputable def letterFrame (x : Letter) : Mˣ :=
  if x.1 then (if x.2 then turn else turn⁻¹) else (if x.2 then 1 else turn ^ 2)

private def letter (x : Letter) : F := if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹

private theorem turn_squared : (turn ^ 2).val = (!![0, -1, 1; 0, -1, 0; 1, -1, 0] : M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, turn, quarterTurn]

private theorem turn_inv_squared : ((turn ^ 2)⁻¹).val = (turn ^ 2).val := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_two, mul_inv_rev, turn, quarterTurn, quarterTurnInv]

private theorem reverse_h : turn ^ 2 * h * (turn ^ 2)⁻¹ = h⁻¹ := by
  apply Units.ext
  simp only [Units.val_mul, turn_inv_squared, turn_squared]
  ext i j; fin_cases i <;> fin_cases j <;> simp [h, hInv, firstMatrix]

private theorem fourth_turn : turn ^ 4 = 1 := by
  have hs : (turn ^ 2)⁻¹ = turn ^ 2 := Units.ext turn_inv_squared
  calc
    turn ^ 4 = turn ^ 2 * turn ^ 2 := by rw [← pow_add]
    _ = (turn ^ 2)⁻¹ * turn ^ 2 := congrArg (fun k => k * turn ^ 2) hs.symm
    _ = 1 := inv_mul_cancel _

private theorem rotated_letter (x : Letter) : source (letter x) = letterFrame x * h * (letterFrame x)⁻¹ := by
  obtain ⟨i, sgn⟩ := x
  cases i <;> cases sgn <;> simp [letter, letterFrame, source_gen, ← reverse_h]
  calc
    _ = turn * (turn ^ 2 * h * (turn ^ 2)⁻¹) * turn⁻¹ := by rw [reverse_h]; group
    _ = (turn⁻¹ * turn ^ 4) * h * (turn⁻¹ * turn ^ 4)⁻¹ := by group
    _ = _ := by simp [fourth_turn]

private def alternate (x y : Letter) : Prop := x.1 ≠ y.1

private def backward (x y : Letter) : Bool :=
  if x.1 then x.2 == y.2 else x.2 != y.2

private theorem step_turn (x y : Letter) (ha : alternate x y) :
    (letterFrame x)⁻¹ * letterFrame y = if backward x y then turn⁻¹ else turn := by
  obtain ⟨i, s⟩ := x
  obtain ⟨j, r⟩ := y
  cases i <;> cases j <;> cases s <;> cases r <;>
    simp [alternate, letterFrame, backward] at ha ⊢
  all_goals
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, mul_inv_rev, turn, quarterTurn, quarterTurnInv]

/-- A signed power of one of the two folding generators. -/
structure SignedSyllable where
  generator : Bool
  positive : Bool
  magnitude : ℕ

def SignedSyllable.word (s : SignedSyllable) : F :=
  letter (s.generator, s.positive) ^ s.magnitude

private noncomputable def SignedSyllable.frame (s : SignedSyllable) : Mˣ :=
  letterFrame (s.generator, s.positive)

private theorem source_syllable (s : SignedSyllable) :
    source s.word = s.frame * h ^ s.magnitude * s.frame⁻¹ := by
  change source (letter (s.generator, s.positive) ^ s.magnitude) = _
  rw [map_pow, rotated_letter, conj_pow]
  rfl

private def syllableBackward (s t : SignedSyllable) : Bool :=
  backward (s.generator, s.positive) (t.generator, t.positive)

private theorem syllable_step (s t : SignedSyllable) (ha : s.generator ≠ t.generator) :
    s.frame⁻¹ * t.frame = if syllableBackward s t then turn⁻¹ else turn :=
  step_turn (s.generator, s.positive) (t.generator, t.positive) ha

/-- A power of the first matrix followed by a positive or negative quarter turn. -/
noncomputable def signedBlockMatrix (p : ℕ × Bool) : M :=
  firstMatrix ^ p.1 * if p.2 then quarterTurnInv else quarterTurn

private noncomputable def block (p : ℕ × Bool) : Mˣ := h ^ p.1 * if p.2 then turn⁻¹ else turn

private theorem block_val (p : ℕ × Bool) : (block p).val = signedBlockMatrix p := by
  obtain ⟨n, b⟩ := p
  cases b <;> simp [block, h, turn, signedBlockMatrix]

/-- Record each syllable's magnitude and its turn to the following syllable.
The terminal turn goes to the supplied endpoint. -/
def signedSyllableTurns : SignedSyllable → List SignedSyllable → SignedSyllable → List (ℕ × Bool)
  | x, [], y => [(x.magnitude, syllableBackward x y)]
  | x, z :: zs, y => (x.magnitude, syllableBackward x z) :: signedSyllableTurns z zs y

def signedSyllableWord (syllables : List SignedSyllable) : F :=
  (syllables.map SignedSyllable.word).prod

private theorem telescope (x y : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x :: xs) ++ [y]).IsChain (fun p q => p.generator ≠ q.generator)) :
    x.frame⁻¹ * ((x :: xs).map (source ∘ SignedSyllable.word)).prod * y.frame =
      ((signedSyllableTurns x xs y).map block).prod := by
  induction xs generalizing x with
  | nil =>
    have hxy := (List.isChain_cons_cons.mp ha).1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Function.comp_apply, source_syllable, signedSyllableTurns, block]
    rw [← syllable_step _ _ hxy]
    group
  | cons z zs ih =>
    have ⟨hxz, htail⟩ := List.isChain_cons_cons.mp ha
    simp only [signedSyllableTurns, List.map_cons, List.prod_cons, Function.comp_apply]
    rw [source_syllable, block, ← syllable_step _ _ hxz, ← ih z htail]
    simp only [List.map_cons, List.prod_cons, Function.comp_apply]
    group

/-- For a cyclically alternating syllable list, changing basis and telescoping
its frames preserves the identity test, with all powers and signs included. -/
theorem rho_signedSyllables_eq_one_iff (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x :: xs) ++ [x]).IsChain (fun p q => p.generator ≠ q.generator)) :
    rho (foldFree (signedSyllableWord (x :: xs))) = 1 ↔
      ((signedSyllableTurns x xs x).map signedBlockMatrix).prod = 1 := by
  have hb := telescope x x xs ha
  have hs : ((x :: xs).map (source ∘ SignedSyllable.word)).prod =
      source (signedSyllableWord (x :: xs)) := by
    rw [signedSyllableWord, map_list_prod, List.map_map]
  rw [hs] at hb
  let blocks := ((signedSyllableTurns x xs x).map block).prod
  have hv : blocks.val = ((signedSyllableTurns x xs x).map signedBlockMatrix).prod := by
    change Units.coeHom M _ = _
    rw [map_list_prod, List.map_map]
    have hcomp : (Units.coeHom M : Mˣ → M) ∘ block = signedBlockMatrix := funext block_val
    rw [hcomp]
  constructor
  · intro hr
    have hsource : source (signedSyllableWord (x :: xs)) = 1 := by simp [source, hr]
    rw [hsource, mul_one, inv_mul_cancel] at hb
    rw [← hv, ← show 1 = blocks from hb]
    rfl
  · intro hr
    have hblocks : blocks = 1 := Units.ext (hv.trans hr)
    rw [show ((signedSyllableTurns x xs x).map block).prod = 1 from hblocks] at hb
    let g := rho (foldFree (signedSyllableWord (x :: xs)))
    change x.frame⁻¹ * (basis⁻¹ * g * basis) * x.frame = 1 at hb
    change g = 1
    calc
      g = (basis * x.frame) * (x.frame⁻¹ * (basis⁻¹ * g * basis) * x.frame) *
          (basis * x.frame)⁻¹ := by group
      _ = 1 := by rw [hb, mul_one, mul_inv_cancel]

private def unitSyllable (x : Letter) : SignedSyllable := ⟨x.1, x.2, 1⟩

private def unitTurns : Letter → List Letter → Letter → List Bool
  | x, [], y => [backward x y]
  | x, z :: zs, y => backward x z :: unitTurns z zs y

private theorem unitTurns_length (x y : Letter) (xs : List Letter) :
    (unitTurns x xs y).length = xs.length + 1 := by
  induction xs generalizing x with
  | nil => rfl
  | cons z zs ih => simp [unitTurns, ih]

private theorem unitTurns_matrix (x y : Letter) (xs : List Letter) :
    ((signedSyllableTurns (unitSyllable x) (xs.map unitSyllable) (unitSyllable y)).map
      signedBlockMatrix) = (unitTurns x xs y).map unitTurn := by
  have hunit (b : Bool) : signedBlockMatrix (1, b) = unitTurn b := by
    cases b <;> simp [signedBlockMatrix, unitTurn, positiveTurn_eq, negativeTurn_eq]
  induction xs generalizing x with
  | nil => simp [signedSyllableTurns, unitTurns, syllableBackward, unitSyllable, hunit]
  | cons z zs ih =>
    simp only [List.map_cons, signedSyllableTurns, unitTurns]
    rw [ih z]
    congr 1
    exact hunit (backward x z)

private theorem unitSyllable_word (xs : List Letter) :
    signedSyllableWord (xs.map unitSyllable) = FreeGroup.mk xs := by
  conv_rhs => rw [← FreeGroup.lift_of_apply (FreeGroup.mk xs), FreeGroup.lift_mk]
  simp only [signedSyllableWord, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, b⟩ _
  cases b <;> simp [SignedSyllable.word, unitSyllable, letter]

/-- A cyclically alternating folding word of at least two unit syllables
has nonidentity integral Burau matrix. The sign is `true` for a positive
letter, as in `FreeGroup.mk`. -/
theorem alternatingUnitWord_ne_one (x : Bool × Bool) (xs : List (Bool × Bool))
    (hl : xs ≠ []) (ha : ((x :: xs) ++ [x]).IsChain (fun p q => p.1 ≠ q.1)) :
    rho (foldFree (FreeGroup.mk (x :: xs))) ≠ 1 := by
  intro hr
  have hchain : ((unitSyllable x :: xs.map unitSyllable) ++ [unitSyllable x]).IsChain
      (fun p q => p.generator ≠ q.generator) := by
    rw [← List.map_cons, ← show List.map unitSyllable [x] = [unitSyllable x] from rfl,
      ← List.map_append, List.isChain_map]
    exact ha
  have hb := (rho_signedSyllables_eq_one_iff _ _ hchain).mp (unitSyllable_word (x :: xs) ▸ hr)
  rw [unitTurns_matrix] at hb
  have hz : 2 ≤ (unitTurns x xs x).length := by
    rw [unitTurns_length]
    cases xs <;> simp_all
  exact unitTurnProduct_ne_one _ hz hb

end Burau4.CubePingPong
