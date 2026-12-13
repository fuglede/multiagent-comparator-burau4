import Proofs.CompassPhaseShift

/-! Two variable slots in arbitrary surroundings. Use the first
slot for P, since exchanging the two letters preserves a zero. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def word (l m r : List Bool) (d : Bool) (i j : ℕ) :=
  l ++ (extra i ++ (m ++ (List.replicate (6*j) d ++ r)))

def cost (d : Bool) (j : ℕ) := if d then 0 else j

def factor (d : Bool) (j : ℕ) := scale6 (cost d j)

def balance (d : Bool) (i j : ℕ) : ℤ := if d then (i : ℤ)+j else (i : ℤ)-j

theorem factor_ne (d : Bool) (j : ℕ) : factor d j ≠ 0 := scale6_ne _

theorem scan (l m r : List Bool) (d : Bool) (i j : ℕ) :
    scanMoment (word l m r d i j) = shiftLast (6*cost d j) (scanMoment (l++(m++r))) := by
  rw [word,scan_insert]
  cases d
  · exact shift_prefix _ _ _ _ (shift_prefix _ _ _ _ (scan_q_extra _ _))
  · change scanMoment (l ++ (m ++ (extra j ++ r))) = _
    rw [← List.append_assoc,scan_insert,List.append_assoc]
    simp [shiftLast,cost]

theorem sign (l m r : List Bool) (d : Bool) (i j : ℕ) :
    (-1 : ℤ)^(word l m r d i j).length = (-1 : ℤ)^(l++m++r).length := by
  rw [show (word l m r d i j).length = (l++m++r).length + 6*(i+j) by
    simp [word,extra]; omega,pow_add,pow_mul]
  norm_num

variable {l m r : List Bool} {d : Bool} {i j a b : ℕ}

theorem collision (hw : pencil (word l m r d i j) 0 0 = 0)
    (hr : pencil (word l m r d a b) 0 0 = 0) :
    balance d i j = balance d a b ∧
    factor d b • firstCol (word l m r d i j) = factor d j • firstCol (word l m r d a b) := by
  have he := scan l m r d i j
  have hf := scan l m r d a b
  simp only [scanMoment_spec,shiftLast,Prod.mk.injEq] at he hf
  obtain ⟨h₁,_,h₂,h₃⟩ := he
  obtain ⟨h₄,_,h₅,h₆⟩ := hf
  have hn : residue (word l m r d i j) = residue (word l m r d a b) := by
    cases d <;> simp [word,residue,extra,List.count_replicate] <;> omega
  have ht := corner_shifted (i := cost d b) (j := cost d j) hw hr (h₁.trans h₄.symm)
    (h₂.trans h₅.symm) (by omega) hn ((sign _ _ _ _ _ _).trans (sign _ _ _ _ _ _).symm)
  refine ⟨?_,ht.2⟩
  have := ht.1
  cases d <;> simp [word,cost,extra,List.count_replicate,balance] at this ⊢ <;> omega

end
end Burau4.Compass.OpenSlot
