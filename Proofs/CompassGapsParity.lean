import Proofs.CompassSlots

/-! While reading a reflection word, remember the parity of the
letters since the last T. Two alternating S,U letters form a power
of the axis. Only an odd such gap requires a swap. -/
namespace Burau4.Compass
open ReflectionWords TurnCollection
noncomputable section

def update (b : Bool) : Color → Bool
  | some true => false
  | _ => !b

def tick (b : Bool) : Color → ℕ
  | some true => b.toNat
  | _ => 0

def lastBit : Bool → List Color → Bool
  | b, [] => b
  | b, i::l => lastBit (update b i) l

def oddGaps : Bool → List Color → ℕ
  | _, [] => 0
  | b, i::l => tick b i + oddGaps (update b i) l

theorem lastBit_reset {l : List Color} (hl : some true ∈ l) (b c : Bool) :
    lastBit b l = lastBit c l := by
  induction l generalizing b c with
  | nil => simp at hl
  | cons i l ih =>
    rw [lastBit,lastBit]
    rcases List.mem_cons.mp hl with rfl|h
    · rfl
    · exact ih h _ _

def swaps (l : List Color) : ℕ := oddGaps (lastBit false l) l

def gate (b : Bool) : G := if b then S else 1

theorem gate_sq (b : Bool) : gate b * gate b = 1 := by cases b <;> simp [gate,SS]

private theorem tick_step {g : G} {n : ℕ} (h : Collected g n) (b : Bool) (i : Color) :
    Collected (g * gate b * symbol i * gate (update b i)) (n + tick b i) := by
  have hu : symbol (some false) = a*S := axis_times_swap.symm
  have hs : symbol none = S := rfl
  have ht : symbol (some true) = TurnCollection.edge := rfl
  rcases i with _|(_|_) <;> cases b <;>
    simp only [gate,update,tick,hu,hs,ht,Bool.toNat_true,Bool.toNat_false,Bool.not_false,
      Bool.not_true,ite_true,Bool.false_eq_true,ite_false,mul_one,Nat.add_zero,
      mul_assoc,SS]
  · exact h
  · exact h
  · simpa only [zpow_one] using h.power 1
  · simpa only [zpow_neg,zpow_one,← axis_inv,mul_assoc] using h.power (-1)
  · exact h.edgeStep
  · simpa only [mul_assoc] using h.cross.edgeStep

theorem collect_gaps {g : G} {n : ℕ} (h : Collected g n) (b : Bool) (l : List Color) :
    Collected (g * gate b * spelling l * gate (lastBit b l)) (n + oddGaps b l) := by
  induction l generalizing g n b with
  | nil =>
    rw [lastBit,oddGaps,show spelling [] = 1 from rfl,mul_one,mul_assoc,gate_sq,mul_one]
    exact h
  | cons i l ih =>
    have he := ih (tick_step h b i) (update b i)
    rw [mul_assoc _ (gate (update b i)) (gate (update b i)),gate_sq,mul_one] at he
    rw [lastBit,oddGaps,show spelling (i::l) = symbol i * spelling l from rfl,
      ← mul_assoc _ (symbol i),← Nat.add_assoc]
    exact he


theorem five_swaps (l : List Color) (hr : l.IsChain (· ≠ ·))
    (hc : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, a ≠ b) (ht : some true ∈ l)
    (he : eval l ^ 2 = 1) : 5 ≤ swaps l := by
  let b := lastBit false l
  have hb : lastBit b l = b := lastBit_reset ht _ false
  let x := gate b * spelling l * gate b
  have hx : Collected x (swaps l) := by
    simpa only [one_mul,hb,zero_add] using! collect_gaps start b l
  have hh : Collected (x*x) (swaps l + swaps l) := by
    simpa only [hb,mul_assoc,x] using! collect_gaps hx b l
  have hxx : x*x = gate b * (spelling l ^ 2) * gate b := by
    unfold x
    rw [mul_assoc (gate b * spelling l) (gate b),← mul_assoc (gate b) (gate b * spelling l),
      ← mul_assoc (gate b) (gate b),gate_sq,one_mul,pow_two]
    simp only [mul_assoc]
  have hk : rep (x*x) = 1 := by
    rw [hxx,map_mul,map_mul,map_pow,rep_spelling,he,mul_one,← map_mul,gate_sq,map_one]
  have hn : x*x ≠ 1 := by
    have hh := spelling_ne_one (l++l) (List.isChain_append.mpr ⟨hr,hr,hc⟩)
      (by have := List.ne_nil_of_mem ht; simp [this])
    have hsq : spelling (l++l) = spelling l ^ 2 := by simp [spelling,pow_two]
    intro e
    rw [hxx] at e
    apply hh
    rw [hsq]
    have hg := congrArg (fun y => gate b * y * gate b) e
    rwa [mul_one,gate_sq,← mul_assoc,← mul_assoc,gate_sq,one_mul,mul_assoc,gate_sq,mul_one] at hg
  have := collected_bound hh hk hn
  omega

theorem Square.gap_count {w : List Bool} (h : Square w) (i : Color)
    (ho : w.length % 2 = 1) :
    some true ∈ route i w ∧ 5 ≤ swaps (route i w) := by
  have he := (power_iff i h.closed 2).mpr h.eq
  obtain ⟨hr,_,hcy⟩ := List.isChain_append.mp (route_chain i w)
  have hh : (route i w).head? = [finish i w].head? := by
    rw [(closed_iff _ _).mp h.closed]
    cases w <;> first | rfl | simp at ho
  have hc : ∀ a ∈ (route i w).getLast?, ∀ b ∈ (route i w).head?, a ≠ b := by rw [hh]; exact hcy
  have ht := odd_square_count _ hr hc (by rwa [route_length]) he (some true)
  have hm := List.count_pos_iff.mp (show 0 < (route i w).count (some true) by omega)
  exact ⟨hm,five_swaps _ hr hc hm he⟩

end
end Burau4.Compass
