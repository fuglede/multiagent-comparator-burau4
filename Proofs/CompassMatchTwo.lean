import Proofs.CompassMatchEdges

/-! For an unpaired template, any two distinct solutions obey bounds on both adjacent sums. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section


namespace Frame

variable {f : Frame} {a b c i j : ℕ}

theorem two_limit (hi : 0 < i)
    (h : f.returns a b c 0) (k : f.returns a b c i) (hp : ¬ f.paired) :
    6*(a+b+i) ≤ f.outer+14 ∧ 6*(b+c+i) ≤ f.outer+14 := by
  obtain ⟨m,hm,_⟩ := exact_projection (a := a) (b := b) (c := c) (f := f) h
  rw [returns_iff hm,Nat.mul_zero,pow_zero] at h
  rw [returns_iff hm] at k
  have he := edge_eq hi (h true) (k true)
  have ha := h false
  have hb := k false
  unfold motion at ha hb
  obtain ⟨hl,hr⟩ := two_plane (by simpa using (powers hi).symm) ha hb
  have hs : ¬ f.silent := fun ht => hp (pairs ht (f.crossed (same hl) (same hr)))
  have ht := edge_live he hs
  have hu := overlap_bound (f.right_cap false (!f.g)) ((f.left_cap false f.g).sign _)
    hl (ht _)
  have hv := overlap_bound (f.right_cap false f.g) ((f.left_cap false (!f.g)).sign _)
    hr (ht _)
  have hw : f.rightBound + f.leftBound = f.outer + 14 := by
    unfold rightBound leftBound outer
    omega
  have hm' := axis_limit (n := f.distance a) (m := m) (a := 6*a) (b := 6*b) (c := 6*c)
    (k := 6*i) (A := f.outerR) (B := f.outerL (f.word a b c).length) f.g
    (f.right_cap true false) ((f.left_cap true false).sign _) hu hv he
  rcases hm' with hz|hh
  · exact (hs (edge_silent hz)).elim
  · omega

theorem two_bounds (hij : i < j)
    (h : f.returns a b c i) (k : f.returns a b c j) (hp : ¬ f.paired) :
    6*(a+b+i+j) ≤ f.outer+14 ∧ 6*(b+c+i+j) ≤ f.outer+14 := by
  have hh : f.returns (a+i) (b+i) (c+i) (j-i) := by
    simpa [returns,Nat.add_assoc,hij.le] using k
  have := two_limit (a := a+i) (b := b+i) (c := c+i) (by omega : 0 < j-i) h hh hp
  omega

end Frame

end
end Burau4.Compass.Match
