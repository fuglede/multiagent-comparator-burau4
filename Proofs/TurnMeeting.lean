import Proofs.TurnInterior

/-! Start just to either side of one turn, scanning outwards in opposite
directions. If both scans reach the same cut, they must agree on an
entire column. This forces the next comparison on each side to cancel. -/
namespace Burau4.TurnCollection.Interior
open TurnDegrees NormalizedReflectionFrame

structure Joint (p q : List (List ℤ)) (w : List ℤ) : Prop where
  left : Reduced p
  right : Reduced q
  turn : w ≠ [] ∧ w.IsChain (· ≠ ·)
  closed : matrixPath (p ++ w :: backwards q) = 1

variable {p q : List (List ℤ)} {w a b c d : List ℤ}

theorem back_back (l : List (List ℤ)) : backwards (backwards l) = l := by
  simp [backwards,List.map_reverse]

theorem joint_of_path (hr : Reduced (p ++ w::q)) (he : matrixPath (p ++ w::q) = 1) :
    Joint p (backwards q) w where
  left := fun t ht => hr t (by simp [ht])
  right := backwards_reduced (fun t ht => hr t (by simp [ht]))
  turn := hr _ (by simp)
  closed := by rwa [back_back]

theorem Joint.shift (h : Joint p (a::q) w) : Joint (a.reverse::p) q w where
  left := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact backwards_reduced h.right _ (by simp [backwards])
    · exact h.left _ ht
  right := fun t ht => h.right _ (by simp [ht])
  turn := h.turn
  closed := by
    have hc := h.closed
    have hr : p ++ w::backwards (a::q) = (p ++ w::backwards q) ++ [a.reverse] := by
      simp [backwards]
    rw [hr] at hc
    change matrixPath ([a.reverse] ++ (p ++ w::backwards q)) = 1
    simp only [matrixPath,List.map_append,List.prod_append] at hc ⊢
    exact mul_eq_one_comm.mp hc

theorem Joint.columns (h : Joint p q w) :
    col p 0 = col q 1 ∧ col p 1 = col q 0 ∧ col p 2 = col q 2 := by
  let W := (w.map atom).prod
  have hh : matrixPath p * (W * swap) * matrixPath (backwards q) = 1 := by
    simpa only [matrixPath,List.map_append,List.prod_append,List.map_cons,List.prod_cons,
      W,mul_assoc] using h.closed
  rw [mul_eq_one_iff_eq_inv,backwards_path,mul_inv_rev,mul_inv_rev,swap_inv,inv_inv] at hh
  have e : matrixPath p * W = swap * matrixPath q := by
    apply mul_right_cancel (b := swap)
    simpa only [mul_assoc] using hh
  have hp := (data_at w h.turn.1 h.turn.2).1
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  have hc := congrArg Units.val e
  simp only [Units.val_mul,W,hs] at hc
  rw [hp.shape] at hc
  have h0 := congrArg (fun m : M => m 0 0) hc
  have h1 := congrArg (fun m : M => m 1 0) hc
  have h2 := congrArg (fun m : M => m 2 0) hc
  simp [Matrix.mul_apply,Fin.sum_univ_three] at h0 h1 h2
  exact ⟨congrArg twist h0,congrArg twist h1,congrArg twist h2⟩

private theorem agree {f g : R} {u v : Window} (hu : u.Holds f) (hv : v.Holds g)
    (he : f = g) (ha : u.a ≠ 0) (hb : v.a ≠ 0) : u.n = v.n ∧ u.a = v.a ∧ u.b = v.b := by
  subst g
  have hn : u.n = v.n := by
    rcases lt_trichotomy u.n v.n with h|h|h
    · exact (hb (hv.first.symm.trans (hu.above _ h))).elim
    · exact h
    · exact (ha (hu.first.symm.trans (hv.above _ h))).elim
  exact ⟨hn,by rw [← hu.first,← hv.first,hn],by rw [← hu.second,← hv.second,hn]⟩

/-- The gap to use if the forward scan advances into the reverse side. -/
def seam (a b c : List ℤ) := (profile a).i + (profile b).L - (profile c).i

def Meets (a b c : List ℤ) (x : Summary) :=
  seam a b c + x.diff = 0 ∧ sgn b*x.prev + x.lead = 0

/-- At the next coefficient the residual from the first side is
determined by the singleton correction on the opposite side. -/
def Residual (a b : List ℤ) (x y : Summary) :=
  ∀ r, x.det = some r →
    y.lead * (r - sgn b * ratio b * x.prev * x.prev) =
    x.lead * x.prev * (if y.synced then 0 else if a.length = 1 then y.prev else 0)

private theorem matched {x y : Summary}
    (hr : Reduced (b::c::p)) (hq : Reduced (a::d::q))
    (hx : recover (sites (b::c::p)) = some x) (hy : recover (sites (a::d::q)) = some y)
    (he : col (b::c::p) 0 = col (a::d::q) 1) (hz : col (b::c::p) 2 = col (a::d::q) 2) :
    Meets a b c x ∧ Residual a b x y := by
  obtain ⟨u,t,v,n,m,K,⟨hm,h0,_,h2⟩,hd,hc,hp,hu,hv,_,_,_,_,hdet⟩ := recovered hr hx
  obtain ⟨r,s,z,k,w,J,⟨hw,_,h1,h3⟩,_,hcy,hpy,hr,_,hs,hs',hsyn,hsk,_⟩ := recovered hq hy
  have hm' : m ≠ 0 := by intro e; simp [e] at hm
  have hw' : w ≠ 0 := by intro e; simp [e] at hw
  obtain ⟨hn,ha,hb⟩ := agree h0 h1 he (mul_ne_zero (mul_ne_zero hm' (sgn_ne b)) hv)
    (mul_ne_zero (neg_ne_zero.mpr hw') (by rwa [hs']))
  obtain ⟨hn',ha',hb'⟩ := agree h2 h3 hz (mul_ne_zero hm' hu) (mul_ne_zero hw' hr)
  simp only [shift,hs,hs'] at hn ha hn' ha' hb hb'
  have tie : sgn b * v.a + u.a = 0 := by
    apply mul_left_cancel₀ hm'
    rw [mul_add,← mul_assoc,ha,ha',neg_mul,neg_add_cancel,mul_zero]
  refine ⟨⟨by unfold seam; omega,by rwa [hc,hp]⟩,?_⟩
  have skew : (if y.synced then 0 else if a.length = 1 then y.prev else 0) = r.b-s.b := by
    cases h : y.synced with
    | true => simp [hsyn h]
    | false => simp [hsk h,hpy]
  have sub : m * (sgn b*(v.b-ratio b*v.a)+u.b) = w*(r.b-s.b) := by
    linear_combination hb + hb' - m*K*tie
  intro e he
  rw [hdet _ he,hcy,hc,hp,skew]
  have hmid : u.b*v.a - u.a*v.b - sgn b*ratio b*v.a*v.a =
      (sgn b*(v.b-ratio b*v.a)+u.b)*v.a := by linear_combination -v.b*tie
  rw [hmid]
  apply mul_left_cancel₀ hm'
  linear_combination r.a*v.a*sub - v.a*(r.b-s.b)*ha'

theorem Joint.matching {x y : Summary} (h : Joint (b::c::p) (a::d::q) w)
    (hx : recover (sites (b::c::p)) = some x) (hy : recover (sites (a::d::q)) = some y) :
    (Meets a b c x ∧ Residual a b x y) ∧ (Meets b a d y ∧ Residual b a y x) := by
  obtain ⟨h0,h1,h2⟩ := h.columns
  exact ⟨matched h.left h.right hx hy h0 h2,
    matched h.right h.left hy hx h1.symm h2.symm⟩

theorem Joint.meet {x y : Summary} (h : Joint (b::c::p) (a::d::q) w)
    (hx : recover (sites (b::c::p)) = some x) (hy : recover (sites (a::d::q)) = some y) :
    Meets a b c x ∧ Meets b a d y := by
  have hh := h.matching hx hy
  exact ⟨hh.1.1,hh.2.1⟩

end Burau4.TurnCollection.Interior
