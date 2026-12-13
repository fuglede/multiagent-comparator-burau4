import Proofs.ReflectionWords
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases

/-! Cyclic reflection words detect precisely the obstruction to Burau faithfulness. -/
namespace Burau4.ReflectionWords

open NormalizedReflectionFrame
open FreeGroup (of)

-- The odd component acts on the free generators by simultaneous inversion.
private abbrev Parity := Multiplicative (ZMod 2)

private def oddBit : Parity := Multiplicative.ofAdd 1

private theorem oddBit_ne_one : oddBit ≠ 1 := by decide

private theorem oddBit_mul_self : oddBit * oddBit = 1 := by decide

private theorem parity_cases (p : Parity) : p = 1 ∨ p = oddBit := by
  change Multiplicative.toAdd p = (0 : ZMod 2) ∨ Multiplicative.toAdd p = 1
  generalize Multiplicative.toAdd p = i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem invert_involutive : Function.Involutive invertGenerators := by
  have h : invertGenerators.comp invertGenerators = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro i
    change invertGenerators (invertGenerators (of i)) = of i
    simp only [invertGenerators, FreeGroup.lift_apply_of, map_inv, inv_inv]
  exact DFunLike.congr_fun h

private def invertAut : MulAut F where
  toFun := invertGenerators
  invFun := invertGenerators
  left_inv := invert_involutive
  right_inv := invert_involutive
  map_mul' := map_mul invertGenerators

private theorem invertAut_mul_self : invertAut * invertAut = 1 := by
  apply DFunLike.ext
  exact invert_involutive

private def action : Parity →* MulAut F where
  toFun p := if p = 1 then 1 else invertAut
  map_one' := ite_eq_left rfl
  map_mul' p q := by
    rcases parity_cases p with rfl | rfl <;> rcases parity_cases q with rfl | rfl <;>
      simp [oddBit_ne_one, oddBit_mul_self, invertAut_mul_self]

private noncomputable def switch : Parity →* Mˣ where
  toFun p := if p = 1 then 1 else swap
  map_one' := ite_eq_left rfl
  map_mul' p q := by
    rcases parity_cases p with rfl | rfl <;> rcases parity_cases q with rfl | rfl <;>
      simp [oddBit_ne_one, oddBit_mul_self, swap_square]

abbrev Extended := F ⋊[action] Parity

private theorem action_odd : action oddBit = invertAut := by
  simp [action, oddBit_ne_one]

private theorem switch_odd : switch oddBit = swap := by
  simp [switch, oddBit_ne_one]

noncomputable def extendedFolded : Extended →* Mˣ :=
  SemidirectProduct.lift folded switch fun p => by
    apply DFunLike.ext
    intro n
    rcases parity_cases p with rfl | rfl
    · simp
    · have hswap : swap⁻¹ = swap := (mul_eq_one_iff_eq_inv'.mp swap_square).symm
      change folded (action oddBit n) = switch oddBit * folded n * (switch oddBit)⁻¹
      rw [action_odd, switch_odd, hswap]
      exact folded_invert n

private def symbolBase : Color → F
  | none => 1
  | some false => of false
  | some true => (of true)⁻¹

def symbol (c : Color) : Extended := ⟨symbolBase c, oddBit⟩

theorem symbol_mul_self (c : Color) : symbol c * symbol c = 1 := by
  have h : invertGenerators (symbolBase c) = (symbolBase c)⁻¹ := by
    cases c with
    | none => simp [symbolBase]
    | some i => cases i <;> simp [symbolBase, invertGenerators, FreeGroup.lift_apply_of]
  apply SemidirectProduct.ext
  · change symbolBase c * action oddBit (symbolBase c) = 1
    rw [action_odd]
    change symbolBase c * invertGenerators (symbolBase c) = 1
    rw [h, mul_inv_cancel]
  · exact oddBit_mul_self

private theorem symbol_inv (c : Color) : (symbol c)⁻¹ = symbol c :=
  (mul_eq_one_iff_eq_inv'.mp (symbol_mul_self c)).symm

theorem extendedFolded_symbol (c : Color) : extendedFolded (symbol c) = reflection c := by
  change folded (symbolBase c) * switch oddBit = reflection c
  rw [switch_odd]
  cases c with
  | none => simp [symbolBase]
  | some i => cases i <;> rfl

theorem extendedFolded_inl (x : F) :
    extendedFolded (SemidirectProduct.inl x) = folded x := by
  change folded x * switch 1 = _
  simp

theorem swap_times_edge :
    symbol none * symbol (some true) = SemidirectProduct.inl (of true) := by
  apply SemidirectProduct.ext
  · change 1 * action oddBit (of true)⁻¹ = of true
    rw [one_mul, action_odd]
    change invertGenerators ((of true)⁻¹) = of true
    simp [invertGenerators, FreeGroup.lift_apply_of]
  · exact oddBit_mul_self

theorem axis_times_swap :
    SemidirectProduct.inl (of false) * symbol none = symbol (some false) := by
  apply SemidirectProduct.ext
  · change of false * action 1 1 = of false
    simp
  · exact one_mul _

/-- The extension is universal for a pair of elements inverted by an involution. -/
theorem lift_pair {H : Type*} [Group H] (x y s : H)
    (hs : s*s = 1) (hx : s*x*s = x⁻¹) (hy : s*y*s = y⁻¹) :
    ∃ f : Extended →* H, f (SemidirectProduct.inl (of false)) = x ∧
      f (SemidirectProduct.inl (of true)) = y ∧ f (symbol none) = s := by
  let g : F →* H := FreeGroup.lift fun b => if b then y else x
  let h : Parity →* H := {
    toFun p := if p = 1 then 1 else s
    map_one' := ite_eq_left rfl
    map_mul' p q := by
      rcases parity_cases p with rfl | rfl <;> rcases parity_cases q with rfl | rfl <;>
        simp [oddBit_ne_one, oddBit_mul_self, hs] }
  have ho : h oddBit = s := by simp [h,oddBit_ne_one]
  have hc : ∀ p : Parity, g.comp (action p).toMonoidHom =
      (MulAut.conj (h p)).toMonoidHom.comp g := by
    intro p
    rcases parity_cases p with rfl|rfl
    · simp; rfl
    rw [action_odd,ho]
    apply FreeGroup.ext_hom
    intro i
    change g (invertGenerators (of i)) = s * g (of i) * s⁻¹
    rw [invertGenerators,FreeGroup.lift_apply_of,map_inv,
      show s⁻¹ = s from (mul_eq_one_iff_eq_inv'.mp hs).symm]
    unfold g
    rw [FreeGroup.lift_apply_of]
    cases i
    · exact hx.symm
    · exact hy.symm
  refine ⟨SemidirectProduct.lift g h (fun p => DFunLike.ext _ _ (DFunLike.congr_fun (hc p))),
    ?_,?_,?_⟩
  · change g (of false) * h 1 = x
    simp [g]
  · change g (of true) * h 1 = y
    simp [g]
  · change g 1 * h oddBit = s
    simp [ho]

/-- Every kernel element has even parity, by the determinant. -/
theorem extended_kernel {x : Extended} (h : extendedFolded x = 1) :
    ∃ w : F, x = SemidirectProduct.inl w ∧ rho (foldFree w) = 1 := by
  obtain ⟨w,p⟩ := x
  rcases parity_cases p with rfl|rfl
  · refine ⟨w,rfl,(rho_eq_one_iff _).mpr ?_⟩
    rwa [← extendedFolded_inl]
  · change folded w * switch oddBit = 1 at h
    rw [switch_odd] at h
    have e := odd_det w
    rw [odd,h,Units.val_one,Matrix.det_one] at e
    have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) e
    norm_num at he

private def freeEval (L : List Color) : Extended := (L.map symbol).prod

private theorem freeEval_cons (c : Color) (L : List Color) :
    freeEval (c :: L) = symbol c * freeEval L := rfl

private theorem freeEval_append (L W : List Color) :
    freeEval (L ++ W) = freeEval L * freeEval W := by
  simp [freeEval]

private theorem freeEval_reverse (L : List Color) : freeEval L.reverse = (freeEval L)⁻¹ := by
  induction L with
  | nil => simp [freeEval]
  | cons c L ih =>
    rw [List.reverse_cons, freeEval_append, ih, freeEval_cons c L, mul_inv_rev, symbol_inv]
    simp [freeEval]

private theorem extendedFolded_freeEval (L : List Color) : extendedFolded (freeEval L) = eval L := by
  induction L with
  | nil => simp [freeEval, eval]
  | cons c L ih =>
    rw [freeEval_cons, map_mul, extendedFolded_symbol, ih]
    rfl

-- The pairs of colors [a, s] and [s, b] represent the free generators.
private theorem even_representation (n : F) :
    ∃ L : List Color, L.length % 2 = 0 ∧ freeEval L = SemidirectProduct.inl n := by
  induction n using FreeGroup.induction_on with
  | one => exact ⟨[], rfl, (map_one SemidirectProduct.inl).symm⟩
  | of i =>
    cases i
    · refine ⟨[some false, none], rfl, ?_⟩
      apply SemidirectProduct.ext
      · change of false * action oddBit 1 = of false
        simp
      · exact oddBit_mul_self
    · refine ⟨[none, some true], rfl, ?_⟩
      simpa [freeEval] using swap_times_edge
  | inv_of n ih =>
    obtain ⟨L, hp, hL⟩ := ih
    refine ⟨L.reverse, by simpa using hp, ?_⟩
    rw [freeEval_reverse, hL, map_inv]
  | mul n m ihn ihm =>
    obtain ⟨L, hp, hL⟩ := ihn
    obtain ⟨W, hq, hW⟩ := ihm
    refine ⟨L ++ W, ?_, by rw [freeEval_append, hL, hW, map_mul]⟩
    rw [List.length_append]
    omega

private theorem odd_representation (n : F) :
    ∃ L : List Color, L.length % 2 = 1 ∧ freeEval L = (⟨n, oddBit⟩ : Extended) := by
  obtain ⟨L, hp, hL⟩ := even_representation n
  refine ⟨L ++ [none], ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · rw [freeEval_append, hL]
    apply SemidirectProduct.ext
    · change n * action (1 : Parity) 1 = n
      simp
    · change 1 * oddBit = oddBit
      simp

private theorem cyclic_representation (n : F)
    (hn : (⟨n, oddBit⟩ : Extended) ^ 2 ≠ 1) :
    ∃ L : List Color, L.IsChain (· ≠ ·) ∧
      (∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b) ∧
      3 ≤ L.length ∧ L.length % 2 = 1 ∧
      ∃ x : Extended, freeEval L = MulAut.conj x (⟨n, oddBit⟩ : Extended) := by
  classical
  let g : Extended := ⟨n, oddBit⟩
  let P (k : ℕ) := ∃ L : List Color, L.length = k ∧ k % 2 = 1 ∧
    ∃ x : Extended, freeEval L = MulAut.conj x g
  have hex : ∃ k, P k := by
    obtain ⟨L, hp, hL⟩ := odd_representation n
    exact ⟨L.length, L, rfl, hp, 1, by simpa [g] using hL⟩
  -- Deleting adjacent equal letters preserves the element. Deleting equal end
  -- letters preserves its conjugacy class. Both preserve odd length.
  obtain ⟨L, hlen, hodd, x, hL⟩ := Nat.find_spec hex
  have hmin (W : List Color) (y : Extended) (hW : freeEval W = MulAut.conj y g)
      (hp : W.length % 2 = 1) : L.length ≤ W.length := by
    rw [hlen]
    exact Nat.find_min' hex ⟨W, rfl, hp, y, hW⟩
  have hoddL : L.length % 2 = 1 := hlen ▸ hodd
  have hchain : L.IsChain (· ≠ ·) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro a b U W e hab
    subst b
    have heval : freeEval (U ++ W) = freeEval L := by
      rw [e, freeEval_append U W, freeEval_append U (a :: a :: W),
        freeEval_cons, freeEval_cons, ← mul_assoc (symbol a), symbol_mul_self, one_mul]
    have hlength : L.length = (U ++ W).length + 2 := by
      simp only [e, List.length_append, List.length_cons]
      omega
    have hm := hmin (U ++ W) x (heval.trans hL) (by omega)
    omega
  have hlarge : 3 ≤ L.length := by
    by_contra! hshort
    cases L with
    | nil => simp at hoddL
    | cons c W =>
      have hW : W.length = 0 := by
        simp only [List.length_cons] at hoddL hshort
        omega
      have hnil := List.length_eq_zero_iff.mp hW
      subst W
      have hsymbol : symbol c = MulAut.conj x g := by
        simpa [freeEval] using hL
      apply hn
      apply (MulAut.conj x).injective
      rw [map_pow, map_one, ← hsymbol, pow_two, symbol_mul_self]
  have hcycle : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b := by
    intro a ha b hb hab
    subst a
    cases L with
    | nil => simp at hlarge
    | cons c W =>
      have hbc : c = b := by simpa using hb
      subst b
      cases W using List.reverseRecOn with
      | nil => simp at hlarge
      | append_singleton U d =>
        have hcd : d = c := by
          rw [← List.cons_append, List.getLast?_append_cons] at ha
          simpa using ha
        subst d
        have hconj : freeEval (c :: (U ++ [c])) =
            MulAut.conj (symbol c) (freeEval U) := by
          rw [freeEval_cons, freeEval_append, MulAut.conj_apply, symbol_inv]
          simp [freeEval, mul_assoc]
        have hU : freeEval U = MulAut.conj (symbol c * x) g := by
          rw [hconj] at hL
          calc
            freeEval U = MulAut.conj (symbol c) (MulAut.conj (symbol c) (freeEval U)) := by
              simp only [MulAut.conj_apply, symbol_inv, ← mul_assoc (symbol c) (symbol c),
                symbol_mul_self, one_mul, mul_assoc, mul_one]
            _ = MulAut.conj (symbol c) (MulAut.conj x g) := by rw [hL]
            _ = MulAut.conj (symbol c * x) g := by simp [MulAut.conj_apply, mul_assoc]
        simp only [List.length_cons, List.length_append, List.length_nil] at hoddL
        have hm := hmin U (symbol c * x) hU (by omega)
        simp only [List.length_cons, List.length_append, List.length_nil] at hm
        omega
  exact ⟨L, hchain, hcycle, hlarge, hoddL, x, hL⟩

/-- Faithfulness holds exactly when every cyclically reduced odd reflection word
of length at least three has a nonidentity matrix square. -/
theorem faithful_iff_cyclic_odd_reflection_square :
    Faithful ↔ ∀ L : List Color, L.IsChain (· ≠ ·) →
      (∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b) →
      3 ≤ L.length → L.length % 2 = 1 → eval L ^ 2 ≠ 1 := by
  constructor
  · intro hf L hchain hcyc hlen _ hs
    obtain ⟨b, hb, hk⟩ := unfaithful_of_reflection_square L hchain hcyc (by omega) hs
    exact hb (hf (hk.trans (map_one rho).symm))
  · intro h
    apply HalfTurnTrace.faithful_iff_trace_one.mpr
    intro n ht
    by_contra hn
    let g : Extended := ⟨n, oddBit⟩
    have hg : g ^ 2 ≠ 1 := by
      intro e
      rw [pow_two] at e
      have he := congrArg SemidirectProduct.left e
      change n * action oddBit n = 1 at he
      rw [action_odd] at he
      exact hn he
    obtain ⟨L, hchain, hcyc, hlen, hodd, x, hL⟩ := cyclic_representation n hg
    have hk := (HalfTurnTrace.trace_iff_kernel n).mp ht
    have hs : (odd n)^2 = 1 := by
      rw [← folded_half_turn]
      exact (rho_eq_one_iff _).mp hk
    have hr : extendedFolded g = odd n := by
      change folded n * switch oddBit = folded n * swap
      rw [switch_odd]
    apply h L hchain hcyc hlen hodd
    rw [← extendedFolded_freeEval, ← map_pow, hL, ← map_pow, MulAut.conj_apply,
      map_mul, map_mul, map_inv]
    change extendedFolded x * extendedFolded (g ^ 2) * (extendedFolded x)⁻¹ = 1
    rw [map_pow, hr, hs, mul_one, mul_inv_cancel]

end Burau4.ReflectionWords
