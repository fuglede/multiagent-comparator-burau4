import Proofs.TurnWindow

/-! A signed two-term recurrence for the interior of a turn product.
Its input at a site is just the degree gap, sign and ratio of the
middle segment. -/
namespace Burau4.TurnCollection.Interior
open LaurentPolynomial TurnDegrees NormalizedReflectionFrame

/-- Sign of the first row of the twisted plane. A descent preserves
the tail sign and an ascent changes it. -/
def sgn : List ℤ → ℤ
  | [] => 1
  | [_] => -1
  | i::j::w => if i-j<0 then -sgn (j::w) else sgn (j::w)

/-- Ratio of the next coefficient to the first in every plane entry. -/
def ratio : List ℤ → ℤ
  | [] => 0
  | [_] => 1
  | i::j::w => 1 + ratio (j::w) + if i-j=1 ∨ i-j= -1 then -1 else 0

theorem sgn_sq (w : List ℤ) : sgn w * sgn w = 1 := by
  induction w with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j l => rw [sgn]; split <;> simpa using ih

theorem sgn_ne (w : List ℤ) : sgn w ≠ 0 := by
  intro h
  have := sgn_sq w
  simp [h] at this

theorem data_at (w : List ℤ) (hn : w ≠ []) (hc : w.IsChain (· ≠ ·)) :
    let p := profile w
    let x := (w.map atom).prod
    Plane x p.i p.j p.H p.L ∧ Crown x p.i p.j p.H p.L (sgn w) (ratio w) := by
  induction w with
  | nil => contradiction
  | cons i l ih =>
    cases l with
    | nil =>
      simp only [profile,sgn,ratio,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      exact ⟨atom_plane i,atom_coeffs i⟩
    | cons j l =>
      obtain ⟨he,hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨u,v⟩ := ih (by simp) hc
      have hp : (profile (j::l)).i = j := by cases l <;> rfl
      have hh : i ≠ (profile (j::l)).i := by rwa [hp]
      have h := (atom_plane i).join u hh
      have e := Crown.join (x := -1) (r := 1) (atom_coeffs i) v
        (by omega) (balance _) (atom_plane i) u hh
      rw [hp] at h e
      simp only [neg_one_mul,neg_neg] at e
      exact ⟨h,e⟩

/-- Multiply two tracked coefficients by a signed monomial with a
specified second-to-first ratio. -/
def shift (x : Window) (m a k : ℤ) : Window :=
  ⟨m+x.n,a*x.a,a*(x.b+k*x.a)⟩

theorem shift_mul {x : Window} {m a k : ℤ} {p q : R}
    (h : x.Holds p) (g : Top q m a k) : (shift x m a k).Holds (q*p) := by
  have hc := coeff_mul_top g.above h.above
  constructor
  · intro i hi
    change m+x.n < i at hi
    rw [hc _ (by omega),h.above _ (by omega),h.above _ (by omega)]
    ring
  · change (q*p).coeff (m+x.n) = a*x.a
    rw [hc _ (by omega),show m+x.n-m=x.n by omega,h.above (m+x.n-(m-1)) (by omega),
      g.first,h.first,mul_zero,add_zero]
  · change (q*p).coeff (m+x.n-1) = a*(x.b+k*x.a)
    rw [hc _ (by omega),show m+x.n-1-m=x.n-1 by omega,show m+x.n-1-(m-1)=x.n by omega,
      g.first,g.second,h.first,h.second]
    ring

theorem shift_shift (w : Window) (m a k n b r : ℤ) :
    shift (shift w m a k) n b r = shift w (n+m) (b*a) (r+k) := by
  unfold shift
  congr 1 <;> ring

private theorem read_shift (w : Window) (m a k i : ℤ) (h : w.n ≤ i) :
    (shift w m a k).read (m+i) = a*w.read i ∧
    (shift w m a k).read (m+i-1) = a*(w.read (i-1)+k*w.read i) := by
  simp only [Window.read,shift]
  have h₁ : i ≠ w.n-1 := by omega
  have h₂ : m+i ≠ m+w.n-1 := by omega
  have h₃ : m+i-1 = m+w.n ↔ i-1=w.n := by omega
  by_cases e : i=w.n
  · subst i; simp [show m+w.n-1 ≠ m+w.n by omega]
  · simp [h₁,h₂,h₃,e]

theorem shift_add (x y : Window) (m a k : ℤ) :
    (shift x m a k).add (shift y m a k) = shift (x.add y) m a k := by
  have h : max (shift x m a k).n (shift y m a k).n = m + max x.n y.n := by
    unfold shift
    dsimp
    omega
  unfold Window.add
  dsimp only
  rw [h,(read_shift x m a k _ (le_max_left _ y.n)).1,
    (read_shift y m a k _ (le_max_right x.n _)).1,
    (read_shift x m a k _ (le_max_left _ y.n)).2,
    (read_shift y m a k _ (le_max_right x.n _)).2]
  unfold shift
  dsimp
  congr 1 <;> ring

structure Site where
  gap : ℤ
  sign : ℤ
  k : ℤ
  single : Bool
  deriving Repr, DecidableEq

def site (a b c : List ℤ) : Site :=
  ⟨(profile a).j + (profile b).L - (profile c).i,sgn b,ratio b,decide (b.length = 1)⟩

def sites : List (List ℤ) → List Site
  | a::b::c::l => site a b c :: sites (b::c::l)
  | _ => []

/-- The two alternatives at a site are to keep it and advance by one,
or to skip it and advance by two. -/
def next (s : Site) (u v : Window) : Window :=
  (shift v (-s.gap) s.sign (-s.k)).add u

def count : List Site → Window × Window
  | [] => (.mono 0,.mono 0)
  | s::l => let t := count l; (next s t.1 t.2,t.1)

private theorem row {x z d b : R} {n a k j h w K : ℤ} {u v : Window} {s : Site}
    (hd : Top d n a k) (hb : Top b (n+j) a k)
    (hx : (shift v (h+j-s.gap) (w*s.sign) (K-s.k)).Holds x)
    (hz : (shift u h w K).Holds z) :
    (shift (next s u v) (n+j+h) (a*w) (k+K)).Holds (d*x+b*z) := by
  have hh := (shift_mul hx hd).add (shift_mul hz hb)
  rw [shift_shift,shift_shift] at hh
  rw [next,← shift_add,shift_shift]
  rw [show n+j+h + -s.gap = n+(h+j-s.gap) by omega,
    mul_assoc a w,show k+K + -s.k = k+(K-s.k) by omega]
  exact hh

noncomputable section
def col (l : List (List ℤ)) (i : Fin 3) : R := twist ((matrixPath l).val i 0)

/-- The three normalized coefficient windows for a suffix, in order
of last, middle and first coordinate. The extra parameter on the
middle coordinate permits an independent second coefficient after
a degree drop. -/
def TracksAt (b c : List ℤ) (l : List (List ℤ)) (u t v : Window) (h w K : ℤ) :=
  let z := col (b::c::l)
  w*w = 1 ∧
    (shift v (h+(profile c).i-(profile b).L) (w*sgn b) (K-ratio b)).Holds (z 0) ∧
    (shift t (h+(profile b).i) (-w) K).Holds (z 1) ∧
    (shift u h w K).Holds (z 2)

def Tracks (b c : List ℤ) (l : List (List ℤ)) (u t v : Window) :=
  ∃ h w K, TracksAt b c l u t v h w K

private def State (b c : List ℤ) (l : List (List ℤ)) :=
  let t := count (sites (b::c::l))
  Tracks b c l t.1 t.1 t.2

private theorem basic {f : R} {m a k : ℤ} (h : Top f m a k) :
    (shift (.mono 0) m a k).Holds f := by
  simp [Window.mono,shift]
  exact ⟨h.above,h.first,h.second⟩

theorem pair (b c : List ℤ) (hr : Reduced [b,c]) :
    Tracks b c [] (.mono 0) (.mono 0) (.mono 0) := by
  obtain ⟨hb,kb⟩ := hr b (by simp)
  obtain ⟨hc,kc⟩ := hr c (by simp)
  obtain ⟨pb,_,bb,_,eb⟩ := data_at b hb kb
  obtain ⟨pc,dc,_,cc,_⟩ := data_at c hc kc
  let B := (b.map atom).prod
  let C := (c.map atom).prod
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  have he : col [b,c] 0 = twist (C.val 1 1) ∧
      col [b,c] 1 = twist (B.val 1 2) * twist (C.val 2 1) ∧
      col [b,c] 2 = twist (B.val 2 2) * twist (C.val 2 1) := by
    unfold col
    simp only [matrixPath,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Units.val_mul]
    rw [pb.shape,pc.shape]
    simp [hs]
  have := balance b
  refine ⟨(profile b).L+((profile c).H-(profile c).i),
    (-sgn b)*(-sgn c),ratio b+ratio c,by rw [neg_mul_neg,mul_mul_mul_comm,sgn_sq,sgn_sq,one_mul],?_⟩
  rw [he.1,he.2.1,he.2.2]
  refine ⟨?_,?_,basic (eb.mul cc)⟩
  · rw [show -sgn b * -sgn c * sgn b = sgn c by
          rw [neg_mul_neg,mul_right_comm,sgn_sq,one_mul]]
    convert basic dc using 2 <;> omega
  · rw [neg_mul_neg,← mul_neg]
    convert basic (bb.mul cc) using 2; omega

theorem advance_at (a b c : List ℤ) (l : List (List ℤ))
    (ha : a ≠ []) (hc : a.IsChain (· ≠ ·)) {u t x : Window} {n w K : ℤ}
    (h : TracksAt b c l u t x n w K) :
    TracksAt a b (c::l) (next (site a b c) u x) (next (site a b c) u x) t
      ((profile a).L+n) (-sgn a*w) (ratio a+K) := by
  obtain ⟨p,d,f,g,e⟩ := data_at a ha hc
  let A := (a.map atom).prod
  let v := col (b::c::l)
  have he : col (a::b::c::l) 0 = v 1 ∧
      col (a::b::c::l) 1 = twist (A.val 1 1) * v 0 + twist (A.val 1 2) * v 2 ∧
      col (a::b::c::l) 2 = twist (A.val 2 1) * v 0 + twist (A.val 2 2) * v 2 := by
    have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
    have hx : (A*swap).val = !![0,1,0;A.val 1 1,0,A.val 1 2;A.val 2 1,0,A.val 2 2] := by
      rw [Units.val_mul,hs]
      conv_lhs => rw [show A.val = _ from p.shape]
      simp [A]
    have hprod : matrixPath (a::b::c::l) = (A*swap) * matrixPath (b::c::l) := rfl
    simp only [col,hprod,Units.val_mul (A*swap),hx]
    simp [Matrix.mul_apply,Fin.sum_univ_three,v,col]
  obtain ⟨hw,hx,hy,hz⟩ := h
  have bal := balance a
  have hn : n+(profile c).i-(profile b).L = n+(profile a).j-(site a b c).gap := by
    simp only [site]; omega
  rw [hn] at hx
  have ey := row (s := site a b c) d f hx hz
  have ez := row (s := site a b c) g (by rw [bal]; exact e) hx hz
  refine ⟨by rw [mul_mul_mul_comm,neg_mul_neg,sgn_sq,hw,one_mul],?_⟩
  rw [he.1,he.2.1,he.2.2]
  refine ⟨?_,?_,?_⟩
  · rw [show -sgn a * w * sgn a = -w by
      rw [neg_mul,neg_mul,mul_right_comm,sgn_sq,one_mul]]
    convert hy using 2 <;> omega
  · rw [neg_mul,neg_neg]
    convert ey using 2; omega
  · rw [bal] at ez
    exact ez

theorem advance (a b c : List ℤ) (l : List (List ℤ))
    (ha : a ≠ []) (hc : a.IsChain (· ≠ ·)) {u t x : Window} (h : Tracks b c l u t x) :
    Tracks a b (c::l) (next (site a b c) u x) (next (site a b c) u x) t := by
  obtain ⟨n,w,K,h⟩ := h
  exact ⟨_,_,_,advance_at a b c l ha hc h⟩

private theorem state (b c : List ℤ) (l : List (List ℤ)) (hr : Reduced (b::c::l)) :
    State b c l := by
  induction l generalizing b c with
  | nil => exact pair b c hr
  | cons d l ih =>
    obtain ⟨hn,hc⟩ := hr b (by simp)
    exact advance b c d l hn hc (ih c d (fun w hw => hr _ (List.mem_cons_of_mem _ hw)))

theorem count_zero (b c : List ℤ) (l : List (List ℤ)) (hr : Reduced (b::c::l))
    (h : (matrixPath (b::c::l)).val 1 0 = 0) :
    (count (sites (b::c::l))).1.a = 0 ∧ (count (sites (b::c::l))).1.b = 0 := by
  obtain ⟨n,w,K,hw,_,hy,_⟩ := state b c l hr
  have ha := hy.first
  have hb := hy.second
  simp only [col,h,map_zero,shift,AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at ha hb
  have hw' : -w ≠ 0 := neg_ne_zero.mpr (by intro h; simp [h] at hw)
  have hx := (mul_eq_zero.mp ha.symm).resolve_left hw'
  rw [hx,mul_zero,add_zero] at hb
  exact ⟨hx,(mul_eq_zero.mp hb.symm).resolve_left hw'⟩

private theorem middle {A D : Mˣ} (U : Mˣ) {i j h l m n p q : ℤ}
    (pa : Plane A i j h l) (pd : Plane D m n p q)
    (hp : A * swap * U * (D * swap) = 1) : U.val 1 0 = 0 := by
  have hc := congrArg (fun u : Mˣ => u.val 0 1) hp
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  simp only [Units.val_mul,hs,Units.val_one] at hc
  rw [pa.shape,pd.shape] at hc
  simpa [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,Matrix.one_apply] using hc

private theorem splitPath (a d : List ℤ) (l : List (List ℤ))
    (he : matrixPath ((a::l) ++ [d]) = 1) :
    (a.map atom).prod * swap * matrixPath l * ((d.map atom).prod * swap) = 1 := by
  simpa only [matrixPath,List.map_append,List.map_cons,List.map_nil,List.prod_append,
    List.prod_cons,List.prod_nil,mul_one] using he

theorem middle_zero (a b c d : List ℤ) (l : List (List ℤ))
    (hr : Reduced (a::b::c::l ++ [d])) (he : matrixPath (a::b::c::l ++ [d]) = 1) :
    (matrixPath (b::c::l)).val 1 0 = 0 := by
  obtain ⟨ha,ka⟩ := hr a (by simp)
  obtain ⟨hd,kd⟩ := hr d (by simp)
  have pa := (data_at a ha ka).1
  have pd := (data_at d hd kd).1
  exact middle _ pa pd (splitPath a d (b::c::l) he)

/-- The outer turns force the (1,0) entry of the interior product to
vanish. Both normalized coefficients must then vanish. -/
theorem closure (a b c d : List ℤ) (l : List (List ℤ))
    (hr : Reduced (a::b::c::l ++ [d])) (he : matrixPath (a::b::c::l ++ [d]) = 1) :
    (count (sites (b::c::l))).1.a = 0 ∧ (count (sites (b::c::l))).1.b = 0 := by
  apply count_zero b c l (by intro w hw; apply hr; simp at hw ⊢; tauto)
  exact middle_zero a b c d l hr he

end
end Burau4.TurnCollection.Interior
