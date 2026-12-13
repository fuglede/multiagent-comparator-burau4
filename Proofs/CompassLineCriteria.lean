import Proofs.CompassClosedPieces

/-! A finite criterion for each number of Q's, with a single
predicted link polynomial and simultaneous tests on all runs. -/
namespace Burau4.Compass.OpenSlot
noncomputable section

theorem Carries.seven {w : List Bool} (hr : Carries w true) (hq : false ∈ w) :
    7 ≤ w.count false ∧ 19 ≤ w.length := by
  obtain ⟨t,ht,hu,hv⟩ := hr.minimal hq
  have := counts t
  have := counts w
  exact ⟨ht.seven.trans hu,by have := ht.nineteen; omega⟩

def scanShift (w : List Bool) := ((scanMoment w).2.2.2 - 1).toNat

def lineTests (w : List Bool) :=
  let a := scanShift w
  let q := w.count false
  state w = .A ∧ toll w = 3*a ∧ a%4 = q%4 ∧ Hex.Balanced (Hex.path w) ∧
  6*((a : ℤ)+q) + spread w + 6*imbalance w ^ 2 ≤ 2*(q : ℤ)^2 ∧
  (q = 7 → a = 7 ∧ spread w = 8 ∧ imbalance w ^ 2 = 1 ∧ badPairs w = 4) ∧
  blockTest w a ∧ pieceTest w a ∧
  BoundedIdle w (a+1) ∧
  ∀ l d n r, w = run l d n r → 0 < n →
    size d (rightSide r) ≠ 0 ∧ recoverRun l d r = n ∧ (d = true → n ≤ a+2)

def lineFamily (q : ℕ) : Set (List Bool) :=
  {w | w.count false = q ∧ 19 ≤ w.length ∧ w.length ≤ signCap q ∧
    (∃ m, w = false :: (m++[false])) ∧ lineTests w}

theorem finite_lines (q : ℕ) : (lineFamily q).Finite :=
  finite_by_length (signCap q) (fun _ hw => hw.2.2.1)

theorem MinimalLine.tests {w : List Bool} (h : MinimalLine w) :
    w ∈ lineFamily (w.count false) := by
  have hp : link w = phase w (scanShift w) * disc := (carries_iff_predicted w).mp h.returns
  obtain ⟨hs,ht⟩ := h.returns.signs hp
  refine ⟨rfl,h.nineteen,h.sign_bound,h.ends (le_trans (by decide) h.seven),hs,ht,
    h.returns.shift_mod hp,h.returns.balanced,h.returns.area hp,fun hq => h.at_seven hq hp,
    h.returns.block_area hp,h.returns.pieces hp,h.limit hp,?_⟩
  rintro l d n r rfl hn
  refine ⟨h.plane hn,h.recover hn,?_⟩
  rintro rfl
  exact h.p_bound hp

theorem faithful_iff_lines :
    Faithful ↔ ∀ q, 7 ≤ q → ∀ w ∈ lineFamily q, link w ≠ predictedLink w := by
  constructor
  · intro hf q hq w hw he
    have hh := (carries_iff_predicted _).mpr he
    exact hh.unfaithful (.inr (List.count_pos_iff.mp (by rw [hw.1]; omega))) hf
  · intro h
    by_contra hf
    obtain ⟨w,hw⟩ := minimalLine_of_not_faithful hf
    exact h _ hw.seven w hw.tests ((carries_iff_predicted _).mp hw.returns)

end
end Burau4.Compass.OpenSlot
