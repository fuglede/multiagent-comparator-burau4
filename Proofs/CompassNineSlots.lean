import Proofs.CompassNineAllocation

/-! The two-slot ambiguity disappears if neither of the connecting
arcs matches the distinguished points modulo three. -/
namespace Burau4.Compass.Nine
noncomputable section

def two (l r : List Bool) (d : Bool) (a b : ℕ) :=
  extra a ++ (l ++ (List.replicate (6*b) d ++ r))

def apart (l r : List Bool) (d : Bool) :=
  finish 0 r ≠ point d ∧ finish (point d) l ≠ 0

def recover (l r : List Bool) : ℕ :=
  (-(target 0 (l++r))).toNat / (if finish 0 (l++r) = 0 then 36 else 18)

variable {l r : List Bool} {d : Bool} {a b k n : ℕ}

theorem two_scan (i : I) (l r : List Bool) (d : Bool) (a b : ℕ) :
    finish i (two l r d a b) = finish i (l++r) ∧
    weight i (two l r d a b) = weight i (l++r) +
      18*(contribution (finish i (l++r)) true * a + contribution (finish i r) d * b) := by
  simp only [two,extra,(scan_append _ _ _).1,weight_append,(many _ _ _).1,(many _ _ _).2]
  exact ⟨trivial,by ring⟩

theorem two_offset (l r : List Bool) (d : Bool) (a b : ℕ) :
    offset (two l r d a b) = offset (l++r) := by
  exact (offset_six [] (l ++ (List.replicate (6*b) d ++ r)) true a).trans
    (offset_six l r d b)

theorem recover_eq (hs : apart l r d) (h : Square (two l r d a b)) : recover l r = a := by
  have he := (square_test h 0).1
  simp only [(two_scan _ _ _ _ _ _).1] at he
  have hh : finish (finish 0 (l++r)) r ≠ point d := by
    intro ht
    apply hs.2
    rw [(scan_append _ l r).1,ht] at he
    exact he
  have hu (i : I) (hi : i ≠ point d) : contribution i d = 0 := by simp [contribution,hi]
  have hw := weight_square h 0
  rw [weight_append,(two_scan _ _ _ _ _ _).1,(two_scan _ _ _ _ _ _).2,(two_scan _ _ _ _ _ _).2,
    hu _ hs.1,hu _ hh,he,two_offset] at hw
  simp only [recover,target,weight_append,contribution,point,sign,ite_true] at hw ⊢
  split_ifs at * <;> omega

theorem two_unique (hs : apart l r d) (h : Square (two l r d a b)) (g : Square (two l r d k n)) :
    a = k ∧ b = n := by
  have he := (recover_eq hs h).symm.trans (recover_eq hs g)
  cases d
  · have := Square.cross_difference (l := l) (r := r) (i := a) (j := b) h
    have := Square.cross_difference (l := l) (r := r) (i := k) (j := n) g
    omega
  · have := same_total (l := l) (r := r) (i := a) (j := b) (a := k) (b := n) h g
    omega

end
end Burau4.Compass.Nine
