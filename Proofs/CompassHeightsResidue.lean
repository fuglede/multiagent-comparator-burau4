import Proofs.CompassHeightsVisits

/-! The narrowest equal-count scalar identity occupies a whole number of triples of levels. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

variable {n : ℕ} {k : ℤ} {w : List Bool}

theorem Least.hit (hm : Least n) (hw : IdentityCycle w) (hb : Band n k w)
    (hk : k < n) : 0 < visits n k w := by
  by_contra! h
  have hh := visits_zero (Nat.eq_zero_of_le_zero h) (by rw [level hw]; omega) hb
  have := hb.start
  rw [show (n : ℤ)-1 = ↑(n-1 : ℕ) by omega] at hh
  have := hm _ _ _ hw hh
  omega

theorem Least.residue (hm : Least n) (hw : IdentityCycle w) (hb : Band n k w) :
    n % 3 = 2 := by
  classical
  by_contra hn
  obtain ⟨u,hu,hs⟩ := hm.ground hw hb
  have ex : ∃ t, ∃ v, IdentityCycle v ∧ Band n 0 v ∧ visits n 0 v = t :=
    ⟨_,u,hu,hs,rfl⟩
  obtain ⟨v,hv,ht,he⟩ := Nat.find_spec ex
  have hh := at_least_five hv ht
  obtain ⟨r,rfl⟩ := first_up hv ht
  have hi := hv.turn (List.isRotated_append (l := [true]) (l' := r))
  have hs : Band n 1 (r++[true]) := by
    simpa using Band.rotate (w := [true]) (v := r) ht (level hv)
  have hc : visits n 1 (r++[true]) = Nat.find ex := by
    have := visits_rotate (n := n) (k := 0) (w := [true]) (v := r) (level hv)
    simpa using this.trans he
  let l := Pivot.legs true (r++[true])
  have hr : Pivot.read true l = r++[true] := (cycle_parse hi.closed true).1
  rw [← hr] at hi hs hc
  have hpos := hm.hit hi hs (by omega)
  have hu := stay true l (by decide : (1:ℤ) % 3 = _) hs
  have hlt := fewer true l (by decide : (1:ℤ) % 3 = _) hs (by omega) (by rw [level hi]; omega)
  have hh := Nat.find_min' ex ⟨_,hi.pivot,by simpa using hu,rfl⟩
  simp only [Bool.toNat_true,Nat.cast_one,sub_self] at hlt
  omega

end
end Burau4.Compass.Heights
