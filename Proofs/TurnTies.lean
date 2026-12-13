import Proofs.TurnBound

/-! A necessary condition at every cyclic cut of a normalized relation.
The test uses only integer comparisons and applies at both Laurent ends. -/
namespace Burau4.TurnCollection
open TurnDegrees LaurentPolynomial NormalizedReflectionFrame

/-- Two indices and the two outward degrees of the first plane entry. -/
structure Profile where
  i : ℤ
  j : ℤ
  H : ℤ
  L : ℤ
  deriving DecidableEq, Repr

/-- Indices are in written product order throughout. The empty profile
is never used on reduced inputs. -/
def profile : List ℤ → Profile
  | [] => ⟨0,0,0,0⟩
  | [i] => ⟨i,i,1,1⟩
  | i::j::l =>
    let p := profile (j::l)
    ⟨i,p.j,1+p.H+max 0 (i-j),1+p.L+max 0 (j-i)⟩

private theorem profile_plane (w : List ℤ) (hn : w ≠ []) (hc : w.IsChain (· ≠ ·)) :
    let p := profile w
    Plane (w.map atom).prod p.i p.j p.H p.L := by
  induction w with
  | nil => contradiction
  | cons i l ih =>
    cases l with
    | nil => simpa [profile] using atom_plane i
    | cons j l =>
      have hp : (profile (j::l)).i = j := by cases l <;> rfl
      obtain ⟨he,hc⟩ := List.isChain_cons_cons.mp hc
      have hh := (atom_plane i).join (ih (by simp) hc) (by rwa [hp])
      rw [hp] at hh
      exact hh

/-- Setting rev to true reads degrees after t ↦ 1/t. -/
def oriented (rev : Bool) (p : Profile) : Profile :=
  if rev then ⟨1-p.i,1-p.j,p.L,p.H⟩ else p

abbrev Slopes := ℤ × ℤ

/-- Act right to left on the two degrees relative to the third. Stop
at the first tie, where a degree comparison alone cannot decide. -/
def step (p : Profile) (v : Slopes) : Option Slopes :=
  if v.1 = p.j then none
  else some (v.2 - (p.H - p.i + max v.1 p.j),p.i)

def scan (rev : Bool) : List (List ℤ) → Slopes → Option Slopes
  | [], v => some v
  | w::l, v => (scan rev l v).bind (step (oriented rev (profile w)))

noncomputable section

private def bar (rev : Bool) : R →+* R :=
  if rev then invert.toRingHom else RingHom.id _

private def Has (rev : Bool) (x : R) (n : ℤ) := (bar rev x).degree = (n : WithBot ℤ)

private theorem Has.mul {r : Bool} {x y : R} {n m : ℤ} (a : Has r x n) (b : Has r y m) :
    Has r (x*y) (n+m) := by
  unfold Has at *
  rw [map_mul,ReflectionSupport.degree_mul,a,b,WithBot.coe_add]

private theorem Has.add {r : Bool} {x y : R} {n m : ℤ} (a : Has r x n) (b : Has r y m)
    (h : n ≠ m) : Has r (x+y) (max n m) := by
  unfold Has at *
  rw [map_add]
  exact deg_add a b h

private theorem read_ends {x : R} {h l : ℤ} (a : Ends x h l) (r : Bool) :
    Has r x (if r then l else h) := by
  cases r
  · exact a.hi
  · exact a.lo

private def State (r : Bool) (v : Fin 3 → R) (s : Slopes) (m : ℤ) : Prop :=
  ∃ z : ℤ, m ≤ z ∧ Has r (v 0) (z+s.1) ∧ Has r (v 1) (z+s.2) ∧ Has r (v 2) z

open Matrix in
private theorem advance {r : Bool} {v : Fin 3 → R} {s t : Slopes}
    {X : Mˣ} {i j H L : ℤ} {m : ℤ} (a : Plane X i j H L)
    (bal : H-i+j = L) (hv : State r v s m)
    (he : step (oriented r ⟨i,j,H,L⟩) s = some t) :
    State r ((X*swap).val *ᵥ v) t (m+1) := by
  let p := oriented r ⟨i,j,H,L⟩
  have hd : Has r (X.val 1 1) p.H := by cases r <;> exact read_ends a.d _
  have hb : Has r (X.val 1 2) (p.H+p.j) := by
    convert read_ends a.b r using 1
    cases r <;> simp [p,oriented]; omega
  have hc : Has r (X.val 2 1) (p.H-p.i) := by
    convert read_ends a.c r using 1
    cases r <;> simp [p,oriented]; omega
  have hg : Has r (X.val 2 2) (p.H-p.i+p.j) := by
    convert read_ends a.e r using 1
    cases r <;> simp [p,oriented]; omega
  obtain ⟨z,hm,hx,hy,hz⟩ := hv
  change step p s = some t at he
  unfold step at he
  split at he
  · contradiction
  next h =>
    obtain rfl := Option.some.inj he
    have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
    refine ⟨z+(p.H-p.i+max s.1 p.j),?_,?_⟩
    · have hp : 0 < p.H - p.i + p.j := by
        have := a.high
        have := a.low
        cases r <;> simp [p,oriented] <;> omega
      omega
    rw [Units.val_mul,a.shape,hs]
    simp [mulVec,dotProduct,Fin.sum_univ_three]
    refine ⟨?_,?_,?_⟩
    · convert hy using 1
    · convert (hd.mul hx).add (hb.mul hz) (by omega) using 1; omega
    · convert (hc.mul hx).add (hg.mul hz) (by omega) using 1; omega

theorem balance (w : List ℤ) :
    (profile w).H - (profile w).i + (profile w).j = (profile w).L := by
  induction w with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => simp [profile]
    | cons j l =>
      have hp : (profile (j::l)).i = j := by cases l <;> rfl
      simp only [profile]
      omega

open Matrix in
private theorem follow {r : Bool} {v : Fin 3 → R} {s t : Slopes}
    (l : List (List ℤ)) (hr : Reduced l) (hv : State r v s 0)
    (he : scan r l s = some t) : State r ((matrixPath l).val *ᵥ v) t l.length := by
  induction l generalizing t with
  | nil =>
    simp [scan] at he
    simpa [he,matrixPath] using hv
  | cons w l ih =>
    rw [scan,Option.bind_eq_some_iff] at he
    obtain ⟨u,hu,ht⟩ := he
    have hh := ih (fun x hx => hr x (by simp [hx])) hu
    obtain ⟨hne,hc⟩ := hr w (by simp)
    have h := advance (profile_plane w hne hc) (balance w) hh ht
    simpa only [matrixPath,List.map_cons,List.prod_cons,Units.val_mul,Matrix.mulVec_mulVec,
      List.length_cons,Nat.cast_add,Nat.cast_one] using h

/-- Without a tie, the outward degree of coordinate three increases
by at least one per turn. This holds for *every* pair of initial slopes. -/
theorem scan_eq_none {l : List (List ℤ)} (hr : Reduced l) (hn : l ≠ [])
    (he : matrixPath l = 1) (r : Bool) (s : Slopes) : scan r l s = none := by
  cases h : scan r l s with
  | none => rfl
  | some t =>
    let v : Fin 3 → R := ![T (if r then -s.1 else s.1),T (if r then -s.2 else s.2),1]
    have hv : State r v s 0 := by
      refine ⟨0,?_⟩
      cases r <;> simp [v,Has,bar,degree_T,ends_one.hi]
    have ht := follow l hr hv h
    rw [he,Units.val_one,Matrix.one_mulVec] at ht
    obtain ⟨z,hz,_,_,hd⟩ := ht
    change (bar r 1).degree = (z : WithBot ℤ) at hd
    rw [map_one,ends_one.hi,WithBot.coe_inj] at hd
    have := List.length_pos_iff.mpr hn
    omega

private abbrev info (r : Bool) (x : List ℤ) := oriented r (profile x)
private def gain (p : Profile) := p.H - p.i + p.j

private theorem next_scan {l : List (List ℤ)} {s t : Slopes} {r : Bool}
    (a : List ℤ) (h : scan r l s = some t) (ht : t.1 < (info r a).j) :
    scan r (a::l) s = some (t.2 - gain (info r a),(info r a).i) := by
  rw [scan,h,Option.bind_some]
  change step (info r a) t = _
  rw [step,ite_eq_right ht.ne,max_eq_right ht.le]
  rfl

/-- At the first two turns in action order the initial slopes are free.
In particular the first outgoing slope of the pair can be arbitrarily low. -/
private theorem start_pair (r : Bool) (b c : List ℤ) (m : ℤ) :
    ∃ s t, scan r [b,c] s = some t ∧ t.1 < m ∧ t.2 = (info r b).i := by
  let k := max 1 ((info r c).i - gain (info r b) - m + 1)
  let u := ((info r b).j + k,(info r c).i)
  let v := ((info r c).j-1,u.1 + gain (info r c))
  have h : scan r [c] v = some u := by
    have hc : scan r [] v = some v := rfl
    have he := next_scan c hc (by simp [v])
    simpa [v,u] using he
  refine ⟨v,(u.2-((info r b).H-(info r b).i+u.1),(info r b).i),?_,?_,rfl⟩
  · rw [scan,h,Option.bind_some]
    change step (info r b) u = _
    have ht : (info r b).j < u.1 := by unfold u k; simp
    rw [step,ite_eq_right ht.ne',max_eq_left ht.le]
  · simp only [u,k,gain]
    omega

/-- A consecutive triple with at least one turn still to its right.
The last triple can be bypassed by choosing the initial slopes. -/
def Obstruction (l : List (List ℤ)) (r : Bool) : Prop :=
  ∃ p a b c q, l = p ++ a::b::c::q ∧ q ≠ [] ∧
    (info r a).j + gain (info r b) ≤ (info r c).i

private theorem survive (r : Bool) (a b : List ℤ) (l : List (List ℤ))
    (h : ¬ Obstruction (a::b::l) r) :
    ∃ s t, scan r (a::b::l) s = some t ∧
      t.1 ≤ (info r b).i - gain (info r a) ∧ t.2 = (info r a).i := by
  induction l generalizing a b with
  | nil =>
    obtain ⟨s,t,he,ht,hy⟩ := start_pair r a b ((info r b).i - gain (info r a))
    exact ⟨s,t,he,ht.le,hy⟩
  | cons c l ih =>
    suffices hx : ∃ s t, scan r (b::c::l) s = some t ∧ t.1 < (info r a).j ∧
        t.2 = (info r b).i by
      obtain ⟨s,t,he,ht,hy⟩ := hx
      exact ⟨s,_,next_scan a he ht,by simp [hy],rfl⟩
    by_cases hl : l = []
    · subst l
      exact start_pair r b c _
    have hh : ¬ Obstruction (b::c::l) r := by
      rintro ⟨p,x,y,z,q,e,hq,hz⟩
      exact h ⟨a::p,x,y,z,q,by rw [e]; rfl,hq,hz⟩
    obtain ⟨s,t,he,ht,hy⟩ := ih b c hh
    refine ⟨s,t,he,?_,hy⟩
    have e : ¬ (info r a).j + gain (info r b) ≤ (info r c).i :=
      fun hle => h ⟨[],a,b,c,l,rfl,hl,hle⟩
    omega

private theorem obstructed {l : List (List ℤ)} (hr : Reduced l) (hn : l ≠ [])
    (he : matrixPath l = 1) (r : Bool) : Obstruction l r := by
  by_contra h
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil hn
  cases l with
  | nil =>
    let v : Slopes := ((info r a).j-1,0)
    have hh : scan r [] v = some v := rfl
    have hs := next_scan a hh (by simp [v])
    rw [scan_eq_none hr (by simp) he] at hs
    contradiction
  | cons b l =>
    obtain ⟨s,t,hs,_⟩ := survive r a b l h
    rw [scan_eq_none hr (by simp) he] at hs
    contradiction

/-- At every cyclic cut an identity requires large index differences in
both directions. The last three turns alone cannot supply either witness. -/
theorem opposed_triples {l : List (List ℤ)} (hr : Reduced l) (hn : l ≠ [])
    (he : matrixPath l = 1) :
    (∃ p a b c q, l = p ++ a::b::c::q ∧ q ≠ [] ∧
      (profile a).j + (profile b).L ≤ (profile c).i) ∧
    (∃ p a b c q, l = p ++ a::b::c::q ∧ q ≠ [] ∧
      (profile c).i + (profile b).H ≤ (profile a).j) := by
  constructor
  · obtain ⟨p,a,b,c,q,eq,hq,h⟩ := obstructed hr hn he false
    exact ⟨p,a,b,c,q,eq,hq,by simpa [info,oriented,gain,balance] using h⟩
  · obtain ⟨p,a,b,c,q,eq,hq,h⟩ := obstructed hr hn he true
    refine ⟨p,a,b,c,q,eq,hq,?_⟩
    simp [info,oriented,gain] at h
    have := balance b
    omega

def ForcedTies (l : List (List ℤ)) : Prop :=
  ∀ p q, l = p ++ q → ∀ r s, scan r (q ++ p) s = none

theorem forced_ties {l : List (List ℤ)} (hr : Reduced l) (hn : l ≠ [])
    (he : matrixPath l = 1) : ForcedTies l := by
  rintro p q rfl
  have hr' : Reduced (q++p) := by
    intro w hw
    apply hr
    simpa [or_comm] using hw
  have hn' : q++p ≠ [] := by simpa [and_comm] using hn
  apply scan_eq_none hr' hn'
  simp only [matrixPath,List.map_append,List.prod_append] at he ⊢
  exact mul_eq_one_comm.mp he

theorem faithful_iff_forced_ties :
    Faithful ↔ ∀ l, Reduced l → 10 ≤ l.length → l.length % 2 = 0 →
      ForcedTies l → matrixPath l ≠ 1 := by
  rw [faithful_iff_turns]
  exact ⟨fun h l hr hl hp _ => h l hr hl hp,fun h l hr hl hp he =>
    h l hr hl hp (forced_ties hr (by intro e; simp [e] at hl) he) he⟩

end
end Burau4.TurnCollection
