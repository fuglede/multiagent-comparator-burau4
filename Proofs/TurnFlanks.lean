import Proofs.TurnDecagon
import Proofs.TurnMirror
import Proofs.TurnOverlap

/-! A strict index comparison forces an interaction on either side.
At ten turns this means two adjacent weak comparisons of the same
sign in each of the two neighboring five-site intervals. -/
namespace Burau4.TurnCollection.Interior

structure Cycle (l : List (List ℤ)) : Prop where
  reduced : Reduced l
  closed : matrixPath l = 1

variable {l p q : List (List ℤ)} {a b c d e f g h i j : List ℤ}

theorem Cycle.rotate (ht : Cycle (p++q)) : Cycle (q++p) where
  reduced := fun w hw => ht.reduced _ (by simpa [or_comm] using hw)
  closed := by
    have hh := ht.closed
    simp only [matrixPath,List.map_append,List.prod_append] at hh ⊢
    exact mul_eq_one_comm.mp hh

theorem Cycle.advance (ht : Cycle (a::l)) : Cycle (l++[a]) :=
  Cycle.rotate (p := [a]) (q := l) ht

theorem Cycle.invert (ht : Cycle l) : Cycle (backwards l) where
  reduced := backwards_reduced ht.reduced
  closed := by
    rw [backwards_path,ht.closed,inv_one,mul_one,NormalizedReflectionFrame.swap_square]

theorem Cycle.mirror (ht : Cycle l) : Cycle (l.map Interior.mirror) :=
  ⟨mirror_reduced ht.reduced,mirror_path _ ht.closed⟩

private theorem nonpos (hb : b ≠ []) (hs : small (site a b c)) :
    difference a c ≤ 0 := by
  have := length_le b
  simp only [small,site,decide_eq_false_iff_not] at hs
  unfold difference
  have : 0 < b.length := List.length_pos_iff.mpr hb
  omega

/-- Omit the turn i. When the comparison across b is strictly
negative, the scan on its right must contain a close pair. -/
theorem Cycle.after_negative (ht : Cycle ((a::b::c::d::e::l) ++ [i,j]))
    (hn : difference a c < 0) : Close (sites (b::c::d::e::l)) := by
  have hu : Cycle ([a,b,c] ++ ((d::e::l) ++ [i,j])) := ht
  have hv : Cycle ((d::e::l) ++ i::[j,a,b,c]) := by
    simpa using hu.rotate
  have hj : Joint (d::e::l) [c.reverse,b.reverse,a.reverse,j.reverse] i :=
    joint_of_path (p := d::e::l) (q := [j,a,b,c]) hv.reduced hv.closed
  rcases hj.double_close with h|h
  · simpa only [List.reverse_reverse] using h
  · have hh := from_close h
    simp only [sites,pairIn,or_false] at hh
    have hk := nonpos (hj.right _ (by simp)).1 hh.1
    rw [back_diff] at hk
    omega

def five (a b c d e : Bool) : Bool :=
  (a && b) || (b && c) || (c && d) || (d && e)

def weak (a c : List ℤ) := decide (difference a c ≤ 0)

private theorem next_five (ht : Cycle [a,b,c,d,e,f,g,h,i,j])
    (hn : difference a c < 0) :
    five (weak b d) (weak c e) (weak d f) (weak e g) (weak f h) = true := by
  have hx := from_close (Cycle.after_negative (l := [f,g,h]) (i := i) (j := j) ht hn)
  simp only [sites,pairIn,or_false] at hx
  simp only [weak,five,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases hx with ha|ha|ha|ha
  · left; left; left
    exact ⟨nonpos (ht.reduced _ (by simp)).1 ha.1,nonpos (ht.reduced _ (by simp)).1 ha.2⟩
  · left; left; right
    exact ⟨nonpos (ht.reduced _ (by simp)).1 ha.1,nonpos (ht.reduced _ (by simp)).1 ha.2⟩
  · left; right
    exact ⟨nonpos (ht.reduced _ (by simp)).1 ha.1,nonpos (ht.reduced _ (by simp)).1 ha.2⟩
  · right
    exact ⟨nonpos (ht.reduced _ (by simp)).1 ha.1,nonpos (ht.reduced _ (by simp)).1 ha.2⟩

private def flip (w : List ℤ) := mirror w.reverse

private theorem flip_diff (ha : a ≠ []) (hb : b ≠ []) :
    difference (flip a) (flip b) = difference b a := by
  rw [flip,flip,mirror_diff (by simpa using ha) (by simpa using hb),back_diff,neg_neg]

def flank (a b c d e f g h i j : ℤ) : Prop :=
  a < 0 →
    five (decide (b ≤ 0)) (decide (c ≤ 0)) (decide (d ≤ 0)) (decide (e ≤ 0)) (decide (f ≤ 0)) = true ∧
    five (decide (f ≤ 0)) (decide (g ≤ 0)) (decide (h ≤ 0)) (decide (i ≤ 0)) (decide (j ≤ 0)) = true

theorem Cycle.flank (ht : Cycle [a,b,c,d,e,f,g,h,i,j]) :
    Interior.flank (difference a c) (difference b d) (difference c e) (difference d f)
      (difference e g) (difference f h) (difference g i) (difference h j)
      (difference i a) (difference j b) := by
  intro hn
  refine ⟨next_five ht hn,?_⟩
  have hj : Cycle [d,e,f,g,h,i,j,a,b,c] := ht.advance.advance.advance
  have hh : Cycle [flip c,flip b,flip a,flip j,flip i,flip h,flip g,flip f,flip e,flip d] :=
    hj.invert.mirror
  have hd {x y : List ℤ} (hx : x ∈ [a,b,c,d,e,f,g,h,i,j]) (hy : y ∈ [a,b,c,d,e,f,g,h,i,j]) :
      difference (flip x) (flip y) = difference y x :=
    flip_diff (ht.reduced _ hx).1 (ht.reduced _ hy).1
  have hc := next_five hh (by rw [hd (by simp) (by simp)]; exact hn)
  simp only [weak] at hc
  rw [hd (by simp) (by simp),hd (by simp) (by simp),hd (by simp) (by simp),
    hd (by simp) (by simp),hd (by simp) (by simp)] at hc
  simp only [five,Bool.or_eq_true,Bool.and_eq_true] at hc ⊢
  tauto

end Burau4.TurnCollection.Interior
