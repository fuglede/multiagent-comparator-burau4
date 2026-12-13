import Proofs.TurnSkew

/-! Recover the exact leading degree after a single cancellation.
Only a determinant of second coefficients is needed to continue.
An unknown determinant can become known again after a strict comparison. -/
namespace Burau4.TurnCollection.Interior
open LaurentPolynomial

structure Summary where
  diff : ℤ
  lead : ℤ
  prev : ℤ
  det : Option ℤ
  synced : Bool
  deriving DecidableEq, Repr

def initial : Summary := ⟨0,1,1,some 0,true⟩

/-- When synced and q is two or more, the new pair agrees with the
current one. Otherwise a preceding drop can add a singleton correction. -/
def update (s : Site) (q c p : ℤ) (d : Option ℤ) (sync : Bool) : Option ℤ :=
  if sync then
    if 1 < q then some 0
    else if 0 < q then some (s.sign*p*c)
    else d.map fun x => s.sign*(-x-s.k*p*c) + if q = -1 then c*c else 0
  else if 0 < q then
    some ((if 1 < q then 0 else s.sign*p*c) + c*(if s.single then p else 0))
  else none

def leadAt (s : Site) (q c p : ℤ) : ℤ :=
  if q < 0 then s.sign*p else if q = 0 then s.sign*p+c else c

def step (s : Site) (x : Summary) : Option Summary :=
  let q := s.gap + x.diff
  let c := leadAt s q x.lead x.prev
  if c = 0 then do
    let d ← x.det
    let y := (d - s.sign*s.k*x.prev*x.prev) / x.prev
    if y = 0 then none else some ⟨-1,y,x.lead,none,false⟩
  else some ⟨max (-q) 0,c,x.lead,update s q x.lead x.prev x.det x.synced,true⟩

def recover (l : List Site) := l.foldr (fun s t => t.bind (step s)) (some initial)

private def det (u v : Window) := u.b*v.a - u.a*v.b

private theorem next_n (s : Site) (u v : Window) :
    (next s u v).n - u.n = max (-(s.gap+(u.n-v.n))) 0 := by
  simp only [next,shift,Window.add]
  omega

private theorem next_a (s : Site) (u v : Window) :
    (next s u v).a = leadAt s (s.gap+(u.n-v.n)) u.a v.a := by
  simp only [next,shift,Window.add,Window.read,leadAt]
  split_ifs <;> omega

private theorem tied (s : Site) (u v : Window) (h : s.gap+(u.n-v.n) = 0) :
    (next s u v).b = s.sign*(v.b-s.k*v.a)+u.b := by
  have he : -s.gap+v.n = u.n := by omega
  simp [next,Window.add,Window.read,shift,he,sub_eq_add_neg]

private theorem det_step (s : Site) (u v : Window) (q : ℤ) (hq : q = s.gap+(u.n-v.n)) :
    det (next s u v) u = if 1 < q then 0 else if 0 < q then s.sign*v.a*u.a
      else s.sign*(-det u v-s.k*v.a*u.a) + if q = -1 then u.a*u.a else 0 := by
  by_cases hp : 0 < q
  · have hh : -s.gap+v.n < u.n := by omega
    unfold det
    rw [next_a]
    simp only [next,shift,Window.add,Window.read,max_eq_right hh.le,leadAt]
    split_ifs <;> first | omega | ring
  · by_cases he : q = 0
    · unfold det
      rw [next_a,tied s u v (by omega)]
      simp [leadAt,← hq,he]
      ring
    · have hh : u.n < -s.gap+v.n := by omega
      unfold det
      rw [next_a]
      simp only [next,shift,Window.add,Window.read,max_eq_left hh.le,leadAt]
      split_ifs <;> first | omega | ring

private def pack (u v : Window) (d : Option ℤ) (sync : Bool) : Summary :=
  ⟨u.n-v.n,u.a,v.a,d,sync⟩

private def Valid (a b : List ℤ) (l : List (List ℤ)) (x : Summary) :=
  ∃ (u t v : Window) (d : Option ℤ) (sync : Bool),
    x = pack u v d sync ∧ Tracks a b l u t v ∧
    u.a ≠ 0 ∧ v.a ≠ 0 ∧ t.n = u.n ∧ t.a = u.a ∧
    (sync = true → t = u) ∧
    (sync = false → u.b-t.b = if a.length = 1 then v.a else 0) ∧
    (∀ e, d = some e → e = det u v)

private theorem update_valid (s : Site) (u t v : Window) (d : Option ℤ) (sync : Bool)
    (ht : sync = true → t = u) (hta : t.a = u.a)
    (hδ : sync = false → u.b-t.b = if s.single then v.a else 0) (hd : ∀ e, d = some e → e = det u v)
    (e : ℤ) (he : update s (s.gap+(u.n-v.n)) u.a v.a d sync = some e) :
    e = det (next s u v) t := by
  cases sync with
  | false =>
    simp only [update,Bool.false_eq_true,↓reduceIte] at he
    split at he
    · next hq =>
      have hh := det_step s u v _ rfl
      simp only [ite_eq_left hq] at hh
      have ha : (next s u v).a = u.a := by
        rw [next_a,leadAt,ite_eq_right (not_lt.mpr hq.le),ite_eq_right hq.ne']
      rw [← Option.some.inj he,← hδ rfl]
      have hp : det (next s u v) t = det (next s u v) u + u.a*(u.b-t.b) := by
        unfold det
        rw [hta,ha]
        ring
      rw [hp,hh]
    · contradiction
  | true =>
    rw [ht rfl,det_step s u v _ rfl]
    simp only [update,↓reduceIte] at he
    split_ifs at he ⊢ <;> try exact (Option.some.inj he).symm
    all_goals obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
    all_goals rw [hd x hx]

private theorem lost (s : Site) (u v : Window) (hu : u.a ≠ 0) (hv : v.a ≠ 0)
    (hs : s.sign ≠ 0) (hz : (next s u v).a = 0) :
    s.gap+(u.n-v.n) = 0 ∧ s.sign*v.a + u.a = 0 ∧
    (det u v - s.sign*s.k*v.a*v.a) / v.a = (next s u v).b := by
  rw [next_a,leadAt] at hz
  split at hz
  · exact (mul_ne_zero hs hv hz).elim
  split at hz
  · next hq =>
    refine ⟨hq,hz,?_⟩
    rw [tied s u v hq,← Int.mul_ediv_cancel (s.sign*(v.b-s.k*v.a)+u.b) hv]
    congr 1
    unfold det
    linear_combination -v.b*hz
  · contradiction

private theorem valid_step (a b c : List ℤ) (l : List (List ℤ))
    (ha : a ≠ []) (hc : a.IsChain (· ≠ ·)) {x y : Summary}
    (h : Valid b c l x) (hy : step (site a b c) x = some y) :
    Valid a b (c::l) y := by
  obtain ⟨u,t,v,d,sync,rfl,h,hu,hv,htn,hta,ht,hδ,hd⟩ := h
  have hh := advance a b c l ha hc h
  let s := site a b c
  let w := next s u v
  have hw : w.a = leadAt s (s.gap+(u.n-v.n)) u.a v.a := next_a _ _ _
  change step s (pack u v d sync) = some y at hy
  simp only [step,pack,← hw] at hy
  split at hy
  · next hz =>
    obtain ⟨hq,hcanc,he⟩ := lost s u v hu hv (sgn_ne b) hz
    obtain ⟨i,j,hij,hij'⟩ := drop_tracks a b c l ha hc h hq hcanc hz
    cases d with
    | none => contradiction
    | some e =>
      rw [hd e rfl] at hy
      simp only [bind,Option.bind,he] at hy
      split at hy
      · contradiction
      · next hne =>
        obtain rfl := Option.some.inj hy
        refine ⟨⟨w.n-1,w.b,i⟩,⟨w.n-1,w.b,j⟩,t,none,false,?_,hij,
          hne,by rw [hta]; exact hu,rfl,rfl,by simp,by simpa [hta] using hij',by simp⟩
        have hn' : w.n - 1 - t.n = -1 := by
          have := next_n s u v
          unfold w
          omega
        simp only [pack,hn',hta]
        rfl
  · next hz =>
    obtain rfl := Option.some.inj hy
    refine ⟨w,w,t,update s (s.gap+(u.n-v.n)) u.a v.a d sync,true,?_,hh,
      hz,by rw [hta]; exact hu,rfl,rfl,fun _ => rfl,by simp,
      update_valid s u t v d sync ht hta (by simpa [s,site] using hδ) hd⟩
    simp only [pack,htn,hta,w,next_n]

theorem recover_cons (s : Site) (l : List Site) :
    recover (s::l) = (recover l).bind (step s) := rfl

private theorem valid_run (b c : List ℤ) (l : List (List ℤ)) (hr : Reduced (b::c::l))
    {x : Summary} (h : recover (sites (b::c::l)) = some x) : Valid b c l x := by
  induction l generalizing b c x with
  | nil =>
    change some initial = some x at h
    obtain rfl := Option.some.inj h
    exact ⟨_,_,_,some 0,true,rfl,pair b c hr,by decide,by decide,rfl,rfl,fun _ => rfl,by simp,
      by intro e he; exact (Option.some.inj he).symm⟩
  | cons d l ih =>
    rw [sites,recover_cons] at h
    obtain ⟨y,hy,hx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hn,hc⟩ := hr b (by simp)
    exact valid_step b c d l hn hc (ih c d (fun w hw => hr _ (List.mem_cons_of_mem _ hw)) hy) hx

/-- Expose the windows certified by a successful scan. A single
common degree and sign suffice for all three coordinates. -/
theorem recovered {b c : List ℤ} {l : List (List ℤ)} {x : Summary}
    (hr : Reduced (b::c::l)) (h : recover (sites (b::c::l)) = some x) :
    ∃ (u t v : Window) (n w K : ℤ),
      TracksAt b c l u t v n w K ∧ x.diff = u.n-v.n ∧ x.lead = u.a ∧ x.prev = v.a ∧
      u.a ≠ 0 ∧ v.a ≠ 0 ∧ t.n = u.n ∧ t.a = u.a ∧
      (x.synced = true → t = u) ∧
      (x.synced = false → u.b-t.b = if b.length = 1 then v.a else 0) ∧
      (∀ e, x.det = some e → e = u.b*v.a - u.a*v.b) := by
  obtain ⟨u,t,v,d,s,rfl,⟨n,w,K,ht⟩,hu,hv,hn,ha,hs,hb,hd⟩ := valid_run b c l hr h
  exact ⟨u,t,v,n,w,K,ht,rfl,rfl,rfl,hu,hv,hn,ha,hs,hb,hd⟩

theorem must_stop (b c : List ℤ) (l : List (List ℤ)) (hr : Reduced (b::c::l))
    (h : (matrixPath (b::c::l)).val 1 0 = 0) : recover (sites (b::c::l)) = none := by
  cases hx : recover (sites (b::c::l)) with
  | none => rfl
  | some x =>
    obtain ⟨u,t,v,_,_,_,ht,hu,_,_,hta,_⟩ := valid_run b c l hr hx
    obtain ⟨n,w,K,hw,_,hy,_⟩ := ht
    have hh := hy.first
    simp only [col,h,map_zero,shift,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,hta] at hh
    exact (mul_ne_zero (neg_ne_zero.mpr (by intro he; simp [he] at hw)) hu hh.symm).elim

theorem recovery_obstruction (a b c d : List ℤ) (l : List (List ℤ))
    (hr : Reduced (a::b::c::l ++ [d])) (he : matrixPath (a::b::c::l ++ [d]) = 1) :
    recover (sites (b::c::l)) = none :=
  must_stop b c l (by intro w hw; apply hr; simp at hw ⊢; tauto)
    (middle_zero a b c d l hr he)

end Burau4.TurnCollection.Interior
