import Proofs.TurnInterior

/-! A cyclic scalar relation. Take the last coordinate at each
cut and eliminate the shared input from two plane equations. -/
namespace Burau4.TurnCollection.Four
open TurnDegrees Interior LaurentPolynomial
noncomputable section

private theorem twist_twice (f : R) : twist (twist f) = f := by
  have ht : twist (T 1) = -T 1 := by rw [twist,eval₂_T,zpow_one]; rfl
  have hu : twist (T (-1)) = -T (-1) := by rw [twist,eval₂_T,zpow_neg_one]; rfl
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    have hc : C a = (a : R) := by simp
    rw [hc,map_intCast,map_intCast]
  | h_add h g => rw [map_add,map_add,h,g]
  | h_C_mul_T n a ih => rw [T_add,← mul_assoc,map_mul,map_mul,ih,ht,map_neg,ht,neg_neg]
  | h_C_mul_T_Z n a ih =>
    rw [sub_eq_add_neg,T_add,← mul_assoc,map_mul,map_mul,ih,hu,map_neg,hu,neg_neg]

def c (w : List ℤ) := twist ((w.map atom).prod.val 2 1)
def e (w : List ℤ) := twist ((w.map atom).prod.val 2 2)

/-- The right segment occurs in reverse order here. -/
def relation (a b : List ℤ) (r s t u : R) : Prop :=
  c b * r + c a * e b * t = c b * e a * s + c a * u

variable (l : List (List ℤ)) [NeZero l.length]

theorem scalar (hr : Reduced l) (he : matrixPath l = 1) (j k : Fin l.length) :
    ∃ z : Fin l.length → R, (∃ i, z i ≠ 0) ∧ z j = 0 ∧ z k = 0 ∧
      ∀ i, relation (l.get i) (l.get (i+1+1)).reverse
        (z (i-1)) (z i) (z (i+1)) (z (i+1+1)) := by
  obtain ⟨z,x,⟨a,ha⟩,hj,hk,h⟩ := Peak.killed_pair l hr he j k
  refine ⟨twist ∘ z,⟨a,?_⟩,by simp [hj],by simp [hk],?_⟩
  · intro hn
    apply ha
    rw [← twist_twice (z a),show twist (z a) = 0 from hn,map_zero]
  · intro i
    obtain ⟨hp,hq⟩ := h i
    simp only [Function.comp_apply,relation,c,e,reverse_atoms,hp,hq,map_add,map_mul]
    ring

private theorem normalize {n : ℕ} (p : Fin n → ℤ) (z : Fin n → R)
    (hz : ∃ i, z i ≠ 0) :
    ∃ m : ℤ, (∀ i d, p i < d → (z i * T m).coeff d = 0) ∧
      ∃ i, (z i * T m).coeff (p i) ≠ 0 := by
  classical
  let S := Finset.univ.biUnion fun i => (z i).coeff.support.image (fun d => d - p i)
  have mem (i : Fin n) (d : ℤ) (h : (z i).coeff d ≠ 0) : d-p i ∈ S :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨d,Finsupp.mem_support_iff.mpr h,rfl⟩⟩
  obtain ⟨i,hi⟩ := hz
  have hn : S.Nonempty := by
    obtain ⟨d,hd,_⟩ := AddMonoidAlgebra.exists_supDegree_mem_support
      (fun a : ℤ => (a : WithBot ℤ)) hi
    exact ⟨_,mem i d (Finsupp.mem_support_iff.mp hd)⟩
  have shift_coeff (j : Fin n) (d : ℤ) :
      (z j * T (-S.max' hn)).coeff d = (z j).coeff (d + S.max' hn) := by
    simp [T,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_mul_single_apply]
  refine ⟨-S.max' hn,?_,?_⟩
  · intro j d hd
    rw [shift_coeff]
    by_contra he
    have := Finset.le_max' S _ (mem _ _ he)
    omega
  · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (S.max'_mem hn)
    obtain ⟨d,hd,h⟩ := Finset.mem_image.mp hj
    refine ⟨j,?_⟩
    rw [shift_coeff,show p j + S.max' hn = d by omega]
    exact Finsupp.mem_support_iff.mp hd

end

def byC (a : List ℤ) (x : Window) :=
  shift x ((profile a).H-(profile a).i) (-sgn a) (ratio a)
def byE (a : List ℤ) (x : Window) :=
  shift x (profile a).L (-sgn a) (ratio a)

/-- Match both coefficients at the largest of the four bounds. -/
def row (a b : List ℤ) (r s t u : Window) : Prop :=
  let v := (byC b r).add (byC a (byE b t))
  let w := (byC b (byE a s)).add (byC a u)
  let n := max v.n w.n
  v.read n = w.read n ∧ v.read (n-1) = w.read (n-1)

private theorem row_of {a b : List ℤ}
    (ha : a ≠ [] ∧ a.IsChain (· ≠ ·)) (hb : b ≠ [] ∧ b.IsChain (· ≠ ·))
    {r s t u : R} {v w x y : Window}
    (hr : v.Holds r) (hs : w.Holds s) (ht : x.Holds t) (hu : y.Holds u)
    (h : relation a b r s t u) : row a b v w x y := by
  obtain ⟨_,_,_,ca,ea⟩ := data_at a ha.1 ha.2
  obtain ⟨_,_,_,cb,eb⟩ := data_at b hb.1 hb.2
  have hp := (shift_mul hr cb).add (shift_mul (shift_mul ht eb) ca)
  have hq := (shift_mul (shift_mul hs ea) cb).add (shift_mul hu ca)
  have aux {v w : Window} {p q : R} (hv : v.Holds p) (hw : w.Holds q) (e : p = q)
      (n : ℤ) (hn : max v.n w.n - 1 ≤ n) : v.read n = w.read n := by
    rw [← hv.read_eq _ (by omega),← hw.read_eq _ (by omega),e]
  simp only [relation,c,e,mul_assoc] at h
  exact ⟨aux hp hq h _ (sub_le_self _ (by decide)),aux hp hq h _ le_rfl⟩

variable (l : List (List ℤ)) [NeZero l.length]

/-- An integer linear system at arbitrary offsets p, with two
indices constrained to be zero. At least one first coefficient
must be nonzero. -/
def Compatible (p : Fin l.length → ℤ) (j k : Fin l.length) : Prop :=
  ∃ A B : Fin l.length → ℤ, (∃ i, A i ≠ 0) ∧ A j = 0 ∧ B j = 0 ∧ A k = 0 ∧ B k = 0 ∧
    ∀ i, let v := fun q => (⟨p q,A q,B q⟩ : Window)
         row (l.get i) (l.get (i+1+1)).reverse
           (v (i-1)) (v i) (v (i+1)) (v (i+1+1))

theorem compatible (hr : Reduced l) (he : matrixPath l = 1)
    (p : Fin l.length → ℤ) (j k : Fin l.length) : Compatible l p j k := by
  obtain ⟨z,hz,hj,hk,h⟩ := scalar l hr he j k
  obtain ⟨m,hm,hn⟩ := normalize p z hz
  let v (i : Fin l.length) := z i * T m
  have hv (i : Fin l.length) :
      Window.Holds ⟨p i,(v i).coeff (p i),(v i).coeff (p i - 1)⟩ (v i) :=
    ⟨hm i,rfl,rfl⟩
  refine ⟨fun i => (v i).coeff (p i),fun i => (v i).coeff (p i-1),hn,
    by simp [v,hj],by simp [v,hj],by simp [v,hk],by simp [v,hk],?_⟩
  intro i
  have ha := hr _ (l.get_mem i)
  have hb := backwards_reduced hr (l.get (i+1+1)).reverse
    (by simp [backwards])
  apply row_of ha hb (hv _) (hv _) (hv _) (hv _)
  have hh := h i
  unfold relation at hh ⊢
  simp only [v,← mul_assoc,← add_mul,hh]

end Burau4.TurnCollection.Four
