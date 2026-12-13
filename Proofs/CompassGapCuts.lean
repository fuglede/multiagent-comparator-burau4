import Proofs.CompassBridgeDegree

/-! The ends with a projector ignore initial or terminal P's.
After removing those P's every nonempty gap splits the cost strictly. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def Trimmed (a b : Bool) (l : List Bool) : Prop :=
  (a = false → ∀ u, l ≠ true::u) ∧ (b = false → ∀ u, l ≠ u++[true])

theorem cost_split (a b : Bool) (p r : List Bool) (n : ℕ) :
    cost a b (p ++ List.replicate n true ++ r) =
      cost a false p + cost false b r := by
  simp [cost,List.count_replicate,Nat.add_assoc]

theorem trimmed_split {a b : Bool} {p r : List Bool} {n : ℕ}
    (ht : Trimmed a b (p ++ List.replicate n true ++ r)) (hn : 0 < n) :
    0 < cost a false p ∧ 0 < cost false b r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  constructor
  · cases a
    · cases p with
      | nil => exact (ht.1 rfl (List.replicate n true ++ r) rfl).elim
      | cons d p =>
        cases d
        · simp [cost]
        · exact (ht.1 rfl _ rfl).elim
    · simp [cost]
  · cases b
    · cases r using List.reverseRecOn with
      | nil =>
        apply False.elim
        apply ht.2 rfl (p ++ List.replicate n true)
        rw [List.append_nil,List.append_assoc,show [true] = List.replicate 1 true from rfl,
          List.replicate_append_replicate]
      | append_singleton r d =>
        cases d
        · simp [cost]
        · exact (ht.2 rfl (p ++ List.replicate (n+1) true ++ r) (List.append_assoc _ _ _).symm).elim
    · simp [cost]

theorem empty_of_cost_zero {a b : Bool} {l : List Bool}
    (ht : Trimmed a b l) (h : cost a b l = 0) : l = [] := by
  cases a <;> cases b <;> simp [cost] at h
  cases l with
  | nil => rfl
  | cons d l =>
    cases d
    · simp at h
    · exact (ht.1 rfl _ rfl).elim

theorem gaps_capped {l : List Bool} {a b : Bool}
    (ht : Trimmed a b l)
    (ih : ∀ s : List Bool, s.length < l.length → ∀ d e, low d e s ≤ cap (cost d e s))
    (h : cap (cost a b l) < low a b l ∨ bridge a b l = 0)
    (p : List Bool) (n : ℕ) (r : List Bool) (e : l = p ++ List.replicate n true ++ r) :
    n ≤ gapCap (cost a b l) (a.toNat + p.count false) := by
  subst l
  obtain rfl|hn := Nat.eq_zero_or_pos n
  · exact Nat.zero_le _
  obtain ⟨hp,hr⟩ := trimmed_split ht hn
  have ha := ih p (by simp; omega) a false
  have hb := ih r (by simp; omega) false b
  rw [cost_split] at h ⊢
  rw [show a.toNat + p.count false = cost a false p from rfl,gapCap,
      ite_eq_right (by omega),Nat.add_sub_cancel_left]
  by_contra! hlen
  obtain ⟨hne,hl⟩ := gap_long (show low a false p + low false b r < n by omega)
  rcases h with hg|hz
  · have := cap_join hp hr
    omega
  · exact hne hz

end
end Burau4.Compass
