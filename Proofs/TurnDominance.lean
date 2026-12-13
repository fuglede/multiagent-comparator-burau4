import Proofs.TurnCaps

/-! Neither diagonal of a nonsingleton plane can occur between
two four-singleton sides. Both would force growth of the same
product, in conflict with norm preservation. -/
namespace Burau4.TurnCollection.Sides
open LaurentPolynomial TurnDegrees Interior
noncomputable section

def Diagonal (D : R) : Prop :=
  ∃ n a, 2 ≤ n ∧ a ≠ 0 ∧ (n = 2 → a = 1) ∧ Head D n a

theorem diagonal {l : List ℤ} (hc : l.IsChain (· ≠ ·)) (hl : 2 ≤ l.length) :
    Diagonal (twist ((l.map atom).prod.val 1 1)) := by
  obtain _|⟨i,_|⟨j,l⟩⟩ := l
  · simp at hl
  · simp at hl
  have hh (w : List ℤ) : (w.length : ℤ) ≤ (profile w).H := by
    induction w with
    | nil => simp [profile]
    | cons a t ih =>
      match t with
      | [] => simp [profile]
      | b::t => simp only [profile,List.length_cons,Nat.cast_succ] at ih ⊢; omega
  have h := (data_at (i::j::l) (by simp) hc).2.1
  refine ⟨_,_,?_,h.nz,?_,h.above,h.first⟩
  · have := hh (i::j::l)
    simp only [List.length_cons,Nat.cast_succ] at this
    omega
  · intro hn
    have := hh (j::l)
    have hne := (List.isChain_cons_cons.mp hc).1
    rw [profile] at hn
    dsimp only at hn
    cases l with
    | nil =>
      simp only [profile] at hn
      simp [sgn,show i-j<0 by omega]
    | cons a l =>
      simp only [List.length_cons,Nat.cast_succ] at this
      have := le_max_left (0 : ℤ) (i-j)
      omega

variable {w u v w' u' v' lo hi : ℤ} {D E f : R}


private theorem high (h : Span (shape w u v) lo hi)
    (he : shape w u v = shape w' u' v') (hd : Diagonal D) :
    ¬Cap (D*N (shape w u v) - X v' * invert (X v)) (6+(hi-lo)) := by
  obtain ⟨n,a,hn,ha,hs,hh⟩ := hd
  rw [bar_X]
  have h₀ := hh.mul (head_N h)
  have hc := (cap_X v').mul (cap_X (-v))
  have hz : a * -((shape w u v).coeff hi * (shape w u v).coeff lo) ≠ 0 :=
    mul_ne_zero ha (neg_ne_zero.mpr (mul_ne_zero h.high h.low))
  intro e
  by_cases hg : 3 + max 0 (-v') + (3 + max 0 (- -v)) < n + (6+(hi-lo))
  · have := (h₀.sub hc hg).lt hz e
    omega
  obtain ⟨rfl,rfl,rfl⟩ := (crossing h he).resolve_left (by omega)
  have hn' : n = 2 := by omega
  obtain rfl := hs hn'
  subst n
  have hx : Head (X (-1)*X (-1)) (2+(6+(lo-lo))) 1 := by
    convert head_X.mul head_X using 1 <;> ring
  have hx' := e (2+(6+(lo-lo))) (by omega)
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,h₀.first,hx.first] at hx'
  nlinarith [sq_nonneg ((shape w u 1).coeff lo)]

private theorem norm_cap (h : Span (shape w u v) lo hi) :
    Cap (N (shape w u v) - X v * invert (X v)) (6+(hi-lo)) := by
  have bound (j : ℤ) : Cap (X j) (max 2 (3-j)) :=
    (head_P.cap.mul (head_P.cap.add (head_J.cap.mul (head_T (-j)).cap))).weaken (by omega)
  rw [bar_X]
  apply ((head_N h).cap.sub ((bound v).mul (bound (-v)))).weaken
  have := spread h
  omega

private theorem larger (h : ¬Cap f lo) :
    ∃ n a, lo < n ∧ a ≠ 0 ∧ Head f n a := by
  unfold Cap at h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  let s := f.coeff.support
  have hm : i ∈ s := Finsupp.mem_support_iff.mpr he
  have hn : s.Nonempty := ⟨i,hm⟩
  refine ⟨s.max' hn,_,hi.trans_le (s.le_max' i hm),Finsupp.mem_support_iff.mp
    (s.max'_mem hn),?_,rfl⟩
  intro j hj
  by_contra e
  exact hj.not_ge (s.le_max' j (Finsupp.mem_support_iff.mpr e))

/-- The diagonal residuals cannot have the product required by
the common value of the middle coordinate. -/
theorem incompatible (he : shape w u v = shape w' u' v')
    (hd : Diagonal D) (he' : Diagonal E)
    (h : (D * N (shape w u v) - X v' * invert (X v)) *
         (E * N (shape w u v) - X v * invert (X v')) =
         (N (shape w u v) - X v * invert (X v)) *
         (N (shape w u v) - X v' * invert (X v'))) : False := by
  obtain ⟨lo,hi,hf⟩ := span w u v
  have hg : Span (shape w' u' v') lo hi := he ▸ hf
  obtain ⟨n,a,hn,ha,hu⟩ := larger (high hf he hd)
  obtain ⟨m,b,hm,hb,hv⟩ := larger (high hg he.symm he')
  have hk := norm_cap hg
  rw [← he] at hv hk
  have hw := hu.mul hv
  rw [h] at hw
  have := hw.lt (mul_ne_zero ha hb) ((norm_cap hf).mul hk)
  omega

end
end Burau4.TurnCollection.Sides
