import Proofs.LaurentPair
import Proofs.SixTurns

/-! Substituting t = -z gives each plane row a common leading sign and
all four plane entries the same positive second-to-first ratio. -/
namespace Burau4.TurnDegrees
open LaurentPolynomial NormalizedReflectionFrame
noncomputable section

private def minusZ : Rˣ := ⟨-T 1,-T (-1),by rw [neg_mul_neg,← T_add]; exact T_zero,
  by rw [neg_mul_neg,← T_add]; exact T_zero⟩

def twist : R →+* R := eval₂ (Int.castRingHom R) minusZ

private theorem tt : twist t = -T 1 := by rw [twist,t,eval₂_T,zpow_one]; rfl
private theorem tu : twist (T (-1)) = -T (-1) := by rw [twist,eval₂_T,zpow_neg_one]; rfl

private theorem axis_twist (n : ℤ) :
    (A^n).val.map twist = !![T (-n),0,0;0,T n,0;0,0,1] := by
  have ha : A.val.map twist = !![T (-1),0,0;0,T 1,0;0,0,1] := by
    rw [A, folded, FreeGroup.lift_apply_of]
    change (Matrix.diagonal ![-T (-1),-t,1]).map twist = _
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [tt,tu]
  have hi : A⁻¹.val.map twist = !![T 1,0,0;0,T (-1),0;0,0,1] := by
    rw [A, folded, FreeGroup.lift_apply_of]
    change (Matrix.diagonal ![-t, -T (-1),1]).map twist = _
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [tt,tu]
  have diag (x y z w : R) :
      !![x,0,0;0,y,0;0,0,1] * !![z,0,0;0,w,0;0,0,1] =
      !![x*z,0,0;0,y*w,0;0,0,1] := by simp
  induction n using Int.induction_on with
  | zero =>
    simp
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
  | succ n ih =>
    rw [zpow_add,zpow_one,Units.val_mul,Matrix.map_mul,ih,ha,diag,← T_add,← T_add,neg_add]
  | pred n ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,Units.val_mul,Matrix.map_mul,ih,hi,diag,← T_add,← T_add,neg_add,neg_neg,neg_neg]

/-- The signed leading data, with the sign and ratio specified. -/
def Crown (X : Mˣ) (i j H L a k : ℤ) : Prop :=
  Top (twist (X.val 1 1)) H a k ∧ Top (twist (X.val 1 2)) (H+j) a k ∧
  Top (twist (X.val 2 1)) (H-i) (-a) k ∧ Top (twist (X.val 2 2)) L (-a) k

structure Leading (X : Mˣ) (i j H L : ℤ) : Prop where
  balance : H-i+j = L
  coeffs : ∃ a k : ℤ, 0 < k ∧
    Top (twist (X.val 1 1)) H a k ∧ Top (twist (X.val 1 2)) (H+j) a k ∧
    Top (twist (X.val 2 1)) (H-i) (-a) k ∧ Top (twist (X.val 2 2)) L (-a) k

theorem atom_twisted (n : ℤ) :
    let s := -T 1 + (-T (-1) : R)
    (atom n).val.map twist =
      !![1,0,0;0,s-1,T n * (s*(1+T (-1)));0,(1+T 1)*T (-n),-(s-1)] := by
  intro s
  have es : twist LaurentNorm.s = s := by
    change twist (t+T (-1)) = _
    rw [map_add,tt,tu]
  have em : E.val.map twist = !![1,0,0;0,s-1,s*(1+T (-1));0,1+T 1,-(s-1)] := by
    rw [E_val]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [tt,tu,es]
  rw [atom,Units.val_mul,Units.val_mul,Matrix.map_mul,Matrix.map_mul,axis_twist,
    axis_twist,em]
  have he : T n * (s-1) * T (-n) = s-1 := by
    rw [mul_right_comm,← T_add,add_neg_cancel,T_zero,one_mul]
  have diag (x y z w b c d e : R) :
      !![x,0,0;0,y,0;0,0,1] * !![1,0,0;0,d,b;0,c,e] * !![z,0,0;0,w,0;0,0,1] =
      !![x*z,0,0;0,y*d*w,y*b;0,c*w,e] := by simp
  rw [diag,he,neg_neg,← T_add,neg_add_cancel,T_zero]

theorem atom_coeffs (n : ℤ) :
    Top (twist ((atom n).val 1 1)) 1 (-1) 1 ∧ Top (twist ((atom n).val 1 2)) (1+n) (-1) 1 ∧
    Top (twist ((atom n).val 2 1)) (1-n) 1 1 ∧ Top (twist ((atom n).val 2 2)) 1 1 1 := by
  let s := -T 1 + (-T (-1) : R)
  have hs : Top s 1 (-1) 0 :=
    (top_T 1).neg.add_lower (top_T (-1)).neg (by decide) 1 (by decide)
  have ho : Top 1 0 1 0 := by simpa using top_T 0
  have hp : Top (s-1) 1 (-1) 1 := by
    rw [sub_eq_add_neg]
    exact hs.add_lower ho.neg (by decide) 1 (by decide)
  have hq : Top (1+T 1) 1 1 1 := by
    rw [add_comm]
    exact (top_T 1).add_lower ho (by decide) 1 (by decide)
  have hb : Top (1+T (-1)) 0 1 1 :=
    ho.add_lower (top_T (-1)) (by decide) 1 (by decide)
  have hm := atom_twisted n
  simp only [← Matrix.map_apply (f := twist),hm]
  refine ⟨hp,?_,?_,hp.neg⟩
  · convert (top_T n).mul (hs.mul hb) using 1 <;> first | rfl | omega
  · convert hq.mul (top_T (-n)) using 1 <;> rfl

private theorem leading_atom (n : ℤ) : Leading (atom n) n n 1 1 :=
  ⟨by omega,-1,1,by decide,atom_coeffs n⟩

private theorem combine {x y : R} {h p a κ d n : ℤ}
    (hx : Top x h a κ) (hy : Top y p (-a) κ) (hd : p-h=d) (hne : d≠0)
    (hn : n=max h p) :
    Top (x+y) n (if d<0 then a else -a) (κ + if d=1 ∨ d= -1 then -1 else 0) := by
  by_cases hh : d < 0
  · rw [ite_eq_left hh]
    convert hx.add_lower hy (by omega) (-1) (by ring) using 1 <;> (try split_ifs) <;> omega
  · rw [ite_eq_right hh,add_comm x]
    convert hy.add_lower hx (by omega) (-1) (by ring) using 1 <;> (try split_ifs) <;> omega

theorem Crown.join {X Y : Mˣ} {i j k m H L P Q x y r s : ℤ}
    (a : Crown X i j H L x r) (b : Crown Y k m P Q y s)
    (ha : H-i+j = L) (hb : P-k+m = Q)
    (u : Plane X i j H L) (v : Plane Y k m P Q) (hne : j ≠ k) :
    Crown (X*Y) i m (H+P+max 0 (j-k)) (L+Q+max 0 (k-j))
      (if j-k<0 then x*y else -(x*y)) (r+s+if j-k=1 ∨ j-k= -1 then -1 else 0) := by
  have he : (X*Y).val = !![1,0,0;
    0,X.val 1 1*Y.val 1 1+X.val 1 2*Y.val 2 1,X.val 1 1*Y.val 1 2+X.val 1 2*Y.val 2 2;
    0,X.val 2 1*Y.val 1 1+X.val 2 2*Y.val 2 1,X.val 2 1*Y.val 1 2+X.val 2 2*Y.val 2 2] := by
    rw [Units.val_mul]
    conv_lhs => rw [u.shape,v.shape]
    simp
  obtain ⟨ad,ab,ac,ae⟩ := a
  obtain ⟨bd,bb,bc,be⟩ := b
  unfold Crown
  rw [he]
  simp [-sub_neg]
  refine ⟨?_,?_,?_,?_⟩
  · have t := ab.mul bc
    rw [mul_neg] at t
    apply combine (d := j-k) (ad.mul bd) t <;> omega
  · have t := ab.mul be
    rw [mul_neg] at t
    apply combine (d := j-k) (ad.mul bb) t <;> omega
  · have t := ae.mul bc
    rw [mul_neg] at t
    rw [apply_ite Neg.neg, ← neg_mul]
    apply combine (d := j-k) (ac.mul bd) t <;> omega
  · have t := ae.mul be
    rw [mul_neg] at t
    rw [apply_ite Neg.neg, ← neg_mul]
    apply combine (d := j-k) (ac.mul bb) t <;> omega

theorem Leading.join {X Y : Mˣ} {i j k m H L P Q : ℤ}
    (a : Leading X i j H L) (b : Leading Y k m P Q)
    (u : Plane X i j H L) (v : Plane Y k m P Q) (hne : j ≠ k) :
    Leading (X*Y) i m (H+P+max 0 (j-k)) (L+Q+max 0 (k-j)) := by
  have ha := a.balance
  have hb := b.balance
  obtain ⟨x,r,hr,hx⟩ := a.coeffs
  obtain ⟨y,s,hs,hy⟩ := b.coeffs
  exact ⟨by omega,_,_,by split <;> omega,Crown.join hx hy ha hb u v hne⟩

/-- A block equipped with the two coefficient estimates in both directions. -/
structure Sharp extends Block where
  front : Leading X i j H L
  rear : Leading X⁻¹ j i L H

def sharpSingle (n : ℤ) : Sharp :=
  ⟨single n,leading_atom n,by change Leading (atom n)⁻¹ n n 1 1; rw [atom_inv]; exact leading_atom n⟩

def sharpJoin (a b : Sharp) (h : a.j ≠ b.i) : Sharp :=
  ⟨join a.toBlock b.toBlock h, a.front.join b.front a.plane b.plane h,by
    simp only [join,mul_inv_rev,add_comm a.L,add_comm a.H]
    exact b.rear.join a.rear b.back a.back h.symm⟩

def Sharp.flip (a : Sharp) : Sharp :=
  ⟨⟨a.X⁻¹,a.j,a.i,a.L,a.H,a.back,by rw [inv_inv]; exact a.plane⟩,
    a.rear,by change Leading a.X⁻¹⁻¹ a.i a.j a.H a.L; rw [inv_inv]; exact a.front⟩

def Sharp.B (a : Sharp) := a.H + a.j
def Sharp.C (a : Sharp) := a.H - a.i

theorem Sharp.flip_B (a : Sharp) : a.flip.B = a.B := by
  change a.L + a.i = a.H + a.j
  have := a.front.balance
  omega

theorem Sharp.flip_C (a : Sharp) : a.flip.C = a.C := by
  change a.L - a.j = a.H - a.i
  have := a.front.balance
  omega

theorem Sharp.sum (a : Sharp) : a.B + a.C = a.H + a.L := by
  have := a.front.balance
  unfold B C
  omega

def Sharp.step (a : Sharp) := turn a.toBlock

end
end Burau4.TurnDegrees
