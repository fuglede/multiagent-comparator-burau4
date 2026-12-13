import Proofs.TurnFour

/-! Local equations on the leading coefficients. Even when all
four bounds tie, the next coefficient can transmit equality across
the middle edge. -/
namespace Burau4.TurnCollection.Four
open Interior

structure Bounds where
  r : ℤ
  s : ℤ
  t : ℤ
  u : ℤ
  unitSigns : Bool

def bounds (a b : List ℤ) (r s t u : ℤ) : Bounds :=
  ⟨(byC b (.mono r)).n,(byC b (byE a (.mono s))).n,
    (byC a (byE b (.mono t))).n,(byC a (.mono u)).n,
    decide (sgn a = -1 ∧ sgn b = -1 ∧ ratio a = 1 ∧ ratio b = 1)⟩

def Bounds.direct (d : Bounds) : Bool :=
  decide (d.s = d.t ∧ d.r < d.s ∧ d.u < d.s)

/-- h is the common amount by which the outer terms trail. -/
def Bounds.level (d : Bounds) (h : ℤ) : Bool :=
  d.unitSigns && decide (d.s = d.t ∧ d.r = d.s-h ∧ d.u = d.s-h)

private theorem eqs {r s t u : Window} (ht : s.n = t.n) (hr : r.n ≤ s.n) (hu : u.n ≤ s.n)
    (h : let v := r.add t
         let w := s.add u
         let n := max v.n w.n
         v.read n = w.read n ∧ v.read (n-1) = w.read (n-1)) :
    r.read s.n + t.a = s.a + u.read s.n ∧
    r.read (s.n-1) + t.b = s.b + u.read (s.n-1) := by
  simp only [Window.add,← ht,max_eq_right hr,max_eq_left hu,max_self] at h
  have hn : s.n - 1 ≠ s.n := by omega
  simpa only [Window.read,← ht,ite_eq_left,ite_eq_right hn] using h

variable {a b : List ℤ} {r s t u : Window}

private theorem direct (h : row a b r s t u)
    (hd : (bounds a b r.n s.n t.n u.n).direct = true) : s.a = t.a := by
  obtain ⟨ht,hr,hu⟩ := of_decide_eq_true hd
  have e := (eqs (r := byC b r) (s := byC b (byE a s)) (t := byC a (byE b t))
    (u := byC a u) ht hr.le hu.le h).1
  have zero {w : Window} {m : ℤ} (h : w.n < m) : w.read m = 0 := by
    simp [Window.read,show m ≠ w.n by omega,show m ≠ w.n-1 by omega]
  rw [zero (w := byC b r) (m := (byC b (byE a s)).n) hr,
    zero (w := byC a u) (m := (byC b (byE a s)).n) hu,zero_add,add_zero] at e
  simp only [byC,byE,shift,← mul_assoc,mul_comm (-sgn a) (-sgn b)] at e
  exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (sgn_ne b))
    (neg_ne_zero.mpr (sgn_ne a))) e.symm

private theorem closeBy (h : row a b r s t u)
    (hd : (bounds a b r.n s.n t.n u.n).level 1 = true) :
    s.a = t.a ∧ r.a + t.b = s.b + u.a := by
  have he : (bounds a b r.n s.n t.n u.n).direct = true := by
    simp only [Bounds.level,Bool.and_eq_true,decide_eq_true_eq] at hd
    simp only [Bounds.direct,decide_eq_true_eq]
    omega
  have ea := direct h he
  rw [Bounds.level,Bool.and_eq_true,decide_eq_true_eq] at hd
  simp only [bounds,decide_eq_true_eq] at hd
  obtain ⟨⟨ha,hb,ka,kb⟩,ht,hr,hu⟩ := hd
  have e := (eqs (r := byC b r) (s := byC b (byE a s)) (t := byC a (byE b t))
    (u := byC a u) ht (hr.le.trans (sub_le_self _ (by decide)))
    (hu.le.trans (sub_le_self _ (by decide))) h).2
  have read {w : Window} {m : ℤ} (h : w.n = m) : w.read m = w.a := by simp [Window.read,h]
  rw [read (w := byC b r) (m := (byC b (byE a s)).n-1) hr,
    read (w := byC a u) (m := (byC b (byE a s)).n-1) hu] at e
  simp only [byC,byE,shift,ha,hb,ka,kb,neg_neg,one_mul] at e
  exact ⟨ea,by omega⟩

private theorem fourWay (h : row a b r s t u)
    (hd : (bounds a b r.n s.n t.n u.n).level 0 = true)
    (hl : r.a = s.a) (hr : t.a = u.a) :
    r.b + t.b + t.a = s.b + u.b + s.a := by
  simp only [Bounds.level,bounds,Bool.and_eq_true,decide_eq_true_eq,sub_zero] at hd
  obtain ⟨⟨ha,hb,ka,kb⟩,ht,h₁,h₂⟩ := hd
  have e := (eqs (r := byC b r) (s := byC b (byE a s)) (t := byC a (byE b t))
    (u := byC a u) ht h₁.le h₂.le h).2
  have read {w : Window} {m : ℤ} (h : w.n = m) : w.read (m-1) = w.b := by
    simp [Window.read,h,show m-1 ≠ m by omega]
  rw [read (w := byC b r) (m := (byC b (byE a s)).n) h₁,
    read (w := byC a u) (m := (byC b (byE a s)).n) h₂] at e
  simp only [byC,byE,shift,ha,hb,ka,kb,neg_neg,one_mul] at e
  omega

variable (l : List (List ℤ)) [NeZero l.length] (p : Fin l.length → ℤ)

def atCut (i : Fin l.length) : Bounds :=
  bounds (l.get i) (l.get (i+1+1)).reverse (p (i-1)) (p i) (p (i+1)) (p (i+1+1))

/-- The extra direct comparisons two places away are unnecessary
for relating the outer endpoints of this five-edge interval. -/
def bridge (i : Fin l.length) : Bool :=
  let d := atCut l p
  (d i).level 0 && (d (i-1)).level 1 && (d (i+1)).level 1

def linked (i : Fin l.length) : Bool :=
  let d := atCut l p
  (d i).direct || (bridge l p i && (d (i-1-1)).direct && (d (i+1+1)).direct)

theorem across (A B : Fin l.length → ℤ)
    (h : ∀ i, let v := fun q => (⟨p q,A q,B q⟩ : Window)
              row (l.get i) (l.get (i+1+1)).reverse
                (v (i-1)) (v i) (v (i+1)) (v (i+1+1)))
    (i : Fin l.length) (hi : bridge l p i = true) :
    A (i-1-1) = A (i+1+1+1) := by
  simp only [bridge,Bool.and_eq_true] at hi
  obtain ⟨⟨hd,h₁⟩,h₂⟩ := hi
  have ha := closeBy (h (i-1)) h₁
  have hb := closeBy (h (i+1)) h₂
  simp only [sub_add_cancel,add_sub_cancel_right] at ha hb
  have hf := fourWay (h i) hd ha.1 hb.1
  dsimp only at hf
  omega

theorem transmit (A B : Fin l.length → ℤ)
    (h : ∀ i, let v := fun q => (⟨p q,A q,B q⟩ : Window)
              row (l.get i) (l.get (i+1+1)).reverse
                (v (i-1)) (v i) (v (i+1)) (v (i+1+1)))
    (i : Fin l.length) (hi : linked l p i = true) : A i = A (i+1) := by
  simp only [linked,Bool.or_eq_true,Bool.and_eq_true] at hi
  rcases hi with hd | ⟨⟨hg,h₃⟩,h₄⟩
  · exact direct (h i) hd
  have hf := across l p A B h i hg
  simp only [bridge,Bool.and_eq_true] at hg
  have ha := (closeBy (h (i-1)) hg.1.2).1
  have hb := (closeBy (h (i+1)) hg.2).1
  have hc := direct (h (i-1-1)) h₃
  have he := direct (h (i+1+1)) h₄
  simp only [sub_add_cancel] at ha hb hc he
  omega

def breaks : Finset (Fin l.length) :=
  Finset.univ.filter fun i => linked l p i = false

private theorem propagate {n : ℕ} [NeZero n] {A : Fin n → ℤ} {j : Fin n}
    (hj : A j = 0) (h : ∀ i, A i = 0 → A (i+1) = 0) (i : Fin n) : A i = 0 := by
  open scoped Fin.NatCast in
    have go (k : ℕ) : A (j+(k : Fin n)) = 0 := by
      induction k with
      | zero => simpa
      | succ k ih => simpa only [Nat.cast_succ,← add_assoc] using h _ ih
    simpa using go (i-j).val

/-- At every choice of integer offsets there must be at least
three cuts where neither local rule transmits equality. -/
theorem three_breaks (hr : Reduced l) (he : matrixPath l = 1) :
    2 < (breaks l p).card := by
  have more (j k : Fin l.length) : ∃ i ∈ breaks l p, j ≠ i ∧ k ≠ i := by
    obtain ⟨A,B,⟨a,ha⟩,hj,_,hk,_,h⟩ := compatible l hr he p (j+1) (k+1)
    by_contra! hn
    apply ha
    apply propagate hj _ a
    intro i hi
    cases hv : linked l p i with
    | true => rw [← transmit l p A B h i hv,hi]
    | false =>
      by_cases hj' : j = i
      · rwa [← hj']
      rw [← hn i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩) hj',hk]
  obtain ⟨i,hi,_⟩ := more 0 0
  obtain ⟨j,hj,hij,_⟩ := more i i
  obtain ⟨k,hk,hik,hjk⟩ := more i j
  exact Finset.two_lt_card.mpr ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩

end Burau4.TurnCollection.Four
