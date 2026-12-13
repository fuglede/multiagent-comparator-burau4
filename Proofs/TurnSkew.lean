import Proofs.TurnRecurrence

/-! A determinant identity recovers the difference of the two second
coefficients after a drop. Only a singleton plane has width two. -/
namespace Burau4.TurnCollection.Interior
open LaurentPolynomial TurnDegrees NormalizedReflectionFrame
noncomputable section

private theorem atom_det (i : ℤ) : (atom i).val.det = -1 := by
  have he : E.val.det = -1 := by
    rw [E,Units.val_mul,Matrix.det_mul,mul_comm,← Matrix.det_mul,← Units.val_mul]
    exact odd_det _
  have hx : (A^i).val.det * (A^(-i)).val.det = 1 := by
    rw [← Matrix.det_mul,← Units.val_mul,← zpow_add,add_neg_cancel,zpow_zero,
      Units.val_one,Matrix.det_one]
  rw [atom,Units.val_mul,Units.val_mul,Matrix.det_mul,Matrix.det_mul,he,mul_neg_one,
    neg_mul,hx]

private theorem det_sign (a : List ℤ) :
    (a.map atom).prod.val.det = 1 ∨ (a.map atom).prod.val.det = -1 := by
  induction a with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,Units.val_mul,Matrix.det_mul,atom_det]
    rcases ih with h|h <;> simp [h]

private theorem minor (a : List ℤ) (l : List (List ℤ)) (ha : a ≠ [])
    (hc : a.IsChain (· ≠ ·)) :
    let A := (a.map atom).prod
    twist (A.val 2 2) * col (a::l) 1 - twist (A.val 1 2) * col (a::l) 2 =
      twist A.val.det * col l 0 := by
  let A := (a.map atom).prod
  have hp := (data_at a ha hc).1
  have hd : A.val.det = A.val 1 1 * A.val 2 2 - A.val 1 2 * A.val 2 1 := by
    unfold A
    conv_lhs => rw [hp.shape]
    simp [Matrix.det_fin_three]
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  have hx : (A*swap).val = !![0,1,0;A.val 1 1,0,A.val 1 2;A.val 2 1,0,A.val 2 2] := by
    rw [Units.val_mul,hs]
    unfold A
    conv_lhs => rw [hp.shape]
    simp
  have he : matrixPath (a::l) = (A*swap)*matrixPath l := rfl
  change twist (A.val 2 2) * col (a::l) 1 - twist (A.val 1 2) * col (a::l) 2 =
      twist A.val.det * col l 0
  simp only [col,he,Units.val_mul (A*swap),hx,hd]
  simp [Matrix.mul_apply,Fin.sum_univ_three]
  ring

private theorem diff_coeff {e b y z : R} {L i σ k w n K : ℤ} {u t : Window}
    (hs : σ*σ=1) (he : Top e L (-σ) k) (hb : Top b (L+i) σ k)
    (hy : (shift t (L+n+i) (-(-σ*w)) (k+K)).Holds y)
    (hz : (shift u (L+n) (-σ*w) (k+K)).Holds z)
    (ht : t.n = u.n) (ht' : t.a = u.a) :
    (e*y-b*z).coeff (L+(L+n+i+t.n)-1) = w*(u.b-t.b) := by
  have h₁ := (shift_mul hy he).second
  have h₂ := (shift_mul hz hb).second
  simp only [shift] at h₁ h₂
  rw [show L+i+(L+n+u.n)-1 = L+(L+n+i+t.n)-1 by omega] at h₂
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,h₁,h₂,ht']
  linear_combination w*(u.b-t.b)*hs
private theorem lowered {f : R} {u : Window} {m a k : ℤ}
    (h : (shift u m a k).Holds f) (hz : u.a = 0) (ha : a*a=1) :
    ∃ b, (shift ⟨u.n-1,u.b,b⟩ m a k).Holds f := by
  let c := f.coeff (m+(u.n-1)-1)
  refine ⟨a*c-k*u.b,?_,?_,?_⟩
  · intro i hi
    change m+(u.n-1) < i at hi
    by_cases e : i=m+u.n
    · rw [e]
      have ht := h.first
      simp only [shift,hz,mul_zero] at ht
      exact ht
    · exact h.above _ (show m+u.n < i by omega)
  · change f.coeff (m+(u.n-1)) = a*u.b
    rw [← add_sub_assoc]
    simpa [shift,hz] using h.second
  · change c = a*(a*c-k*u.b+k*u.b)
    rw [sub_add_cancel,← mul_assoc,ha,one_mul]

private theorem wide (a : List ℤ) (ha : a ≠ []) (hc : a.IsChain (· ≠ ·))
    (hl : a.length ≠ 1) : 2 < (profile a).H + (profile a).L := by
  match a with
  | [] | [_] => simp at ha hl
  | i::j::l =>
    have h := (data_at (j::l) (by simp) (List.isChain_cons_cons.mp hc).2).1
    have := h.high
    have := h.low
    simp only [profile]
    omega

/-- After lowering both degree bounds, the new second coefficients
differ by minus the previous leading coefficient on a singleton
plane. They coincide on every wider plane. -/
theorem drop_tracks (a b c : List ℤ) (l : List (List ℤ))
    (ha : a ≠ []) (hc : a.IsChain (· ≠ ·)) {u t v : Window}
    (h : Tracks b c l u t v)
    (hq : (site a b c).gap + (u.n-v.n) = 0)
    (he : (site a b c).sign*v.a + u.a = 0)
    (hz : (next (site a b c) u v).a = 0) :
    let r := next (site a b c) u v
    ∃ i j, Tracks a b (c::l) ⟨r.n-1,r.b,i⟩ ⟨r.n-1,r.b,j⟩ t ∧
      i-j = if a.length = 1 then u.a else 0 := by
  let r := next (site a b c) u v
  have hn : r.n = u.n := by
    simp only [r,next,shift,Window.add]
    omega
  obtain ⟨n,w,K,h⟩ := h
  have hw : w ≠ 0 := by intro e; have := h.1; simp [e] at this
  have hx := h.2.1
  obtain ⟨hw',hx',hy',hz'⟩ := advance_at a b c l ha hc h
  obtain ⟨j,hj⟩ := lowered hy' hz (by rw [neg_mul_neg,hw'])
  obtain ⟨i,hi⟩ := lowered hz' hz hw'
  refine ⟨i,j,⟨_,_,_,hw',hx',hj,hi⟩,?_⟩
  obtain ⟨_,_,hb,_,he'⟩ := data_at a ha hc
  have bal := balance a
  rw [show (profile a).H+(profile a).j = (profile a).L+(profile a).i by omega] at hb
  have hh := diff_coeff (sgn_sq a) he' hb hj hi rfl rfl
  rw [minor a (b::c::l) ha hc] at hh
  let m := (profile a).L+((profile a).L+n+(profile a).i+(r.n-1))-1
  change (twist (a.map atom).prod.val.det * col (b::c::l) 0).coeff m = w*(i-j) at hh
  simp only [site] at hq he
  apply mul_left_cancel₀ hw
  rw [← hh]
  split
  · next hl =>
    have hwid : (profile a).H + (profile a).L = 2 := by
      obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp hl
      rfl
    have hd : (a.map atom).prod.val.det = -1 := by
      obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp hl
      simpa using atom_det k
    have h₁ := hx.first
    simp only [shift] at h₁
    rw [show m = n+(profile c).i-(profile b).L+v.n by unfold m; omega,hd]
    simp [h₁]
    linear_combination -w*he
  · next hl =>
    have := wide a ha hc hl
    have h₁ := hx.above m (by simp only [shift]; unfold m; omega)
    rcases det_sign a with hd|hd <;> simp [hd,h₁]

end
end Burau4.TurnCollection.Interior
