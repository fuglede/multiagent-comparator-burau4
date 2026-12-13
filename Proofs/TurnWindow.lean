import Proofs.TurnIntervals

/-! A signed two-coefficient computation on arbitrary paths. At a tie
we keep the bound even if both tracked coefficients vanish. -/
namespace Burau4.TurnCollection
open LaurentPolynomial TurnDegrees NormalizedReflectionFrame Matrix

structure Window where
  n : ℤ
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace Window
def read (w : Window) (i : ℤ) := if i=w.n then w.a else if i=w.n-1 then w.b else 0
def add (w v : Window) : Window :=
  let n := max w.n v.n
  ⟨n,w.read n + v.read n,w.read (n-1) + v.read (n-1)⟩

/-- Each nonzero plane entry of a twisted atom starts with two copies of a. -/
def scale (w : Window) (m a : ℤ) : Window := ⟨m+w.n,a*w.a,a*w.b+a*w.a⟩
def mono (n : ℤ) : Window := ⟨n,1,0⟩

structure Holds (w : Window) (p : R) : Prop where
  above : ∀ i, w.n < i → p.coeff i = 0
  first : p.coeff w.n = w.a
  second : p.coeff (w.n-1) = w.b

variable {w v : Window} {p q : R}

theorem init (n : ℤ) : (mono n).Holds (T n) :=
  ⟨(top_T n).above,(top_T n).first,(top_T n).second⟩

theorem Holds.read_eq (h : w.Holds p) (i : ℤ) (hi : w.n-1 ≤ i) : p.coeff i = w.read i := by
  unfold read
  split_ifs with he he
  · rw [he,h.first]
  · rw [he,h.second]
  · exact h.above i (by omega)

theorem Holds.add (h : w.Holds p) (g : v.Holds q) : (w.add v).Holds (p+q) := by
  constructor
  · simp only [Window.add]
    intro i hi
    simp [h.above i (by omega),g.above i (by omega)]
  · simp [Window.add,h.read_eq _ (show w.n-1 ≤ max w.n v.n by omega),
      g.read_eq _ (show v.n-1 ≤ max w.n v.n by omega)]
  · simp [Window.add,h.read_eq _ (show w.n-1 ≤ max w.n v.n-1 by omega),
      g.read_eq _ (show v.n-1 ≤ max w.n v.n-1 by omega)]

theorem Holds.scale {m a : ℤ} (h : w.Holds p) (g : Top q m a 1) :
    (w.scale m a).Holds (q*p) := by
  have hc := coeff_mul_top g.above h.above
  constructor
  · intro i hi
    change m+w.n < i at hi
    rw [hc _ (by omega),h.above _ (by omega),h.above _ (by omega)]
    ring
  · change (q*p).coeff (m+w.n) = a*w.a
    rw [hc _ (by omega),show m+w.n-m=w.n by omega,h.above (m+w.n-(m-1)) (by omega),
      g.first,h.first,mul_zero,add_zero]
  · change (q*p).coeff (m+w.n-1) = a*w.b+a*w.a
    rw [hc _ (by omega),show m+w.n-1-m=w.n-1 by omega,show m+w.n-1-(m-1)=w.n by omega,
      g.first,g.second,h.first,h.second,mul_one]
end Window

structure Windows where
  x : Window
  y : Window
  z : Window
  deriving DecidableEq, Repr

namespace Windows
def reflect (k : ℤ) (u : Windows) : Windows :=
  ⟨u.x,(u.y.scale 1 (-1)).add (u.z.scale (1+k) (-1)),
    (u.y.scale (1-k) 1).add (u.z.scale 1 1)⟩

def run (l : List (List ℤ)) (u : Windows) : Windows :=
  l.foldr (fun w v => w.foldr reflect ⟨v.y,v.x,v.z⟩) u

private def Holds (u : Windows) (v : Fin 3 → R) :=
  u.x.Holds (v 0) ∧ u.y.Holds (v 1) ∧ u.z.Holds (v 2)

private noncomputable def act (X : Mˣ) (v : Fin 3 → R) := X.val.map twist *ᵥ v

private theorem act_mul (X Y : Mˣ) (v : Fin 3 → R) :
    act (X*Y) v = act X (act Y v) := by
  simp [act,Matrix.map_mul,mulVec_mulVec]

variable {u : Windows} {v : Fin 3 → R}

private theorem Holds.reflect (h : u.Holds v) (k : ℤ) :
    (Windows.reflect k u).Holds (act (atom k) v) := by
  obtain ⟨d,b,c,e⟩ := atom_coeffs k
  have hs := (atom_plane k).shape
  unfold Holds act
  rw [hs]
  simp [mulVec,dotProduct,Fin.sum_univ_three,Windows.reflect]
  exact ⟨h.1,(h.2.1.scale d).add (h.2.2.scale b),(h.2.1.scale c).add (h.2.2.scale e)⟩

private theorem Holds.segment (h : u.Holds v) (w : List ℤ) :
    (w.foldr Windows.reflect ⟨u.y,u.x,u.z⟩).Holds (act ((w.map atom).prod * swap) v) := by
  induction w with
  | nil =>
    have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
    simp [Holds,act,hs,mulVec,dotProduct,Fin.sum_univ_three]
    exact ⟨h.2.1,h.1,h.2.2⟩
  | cons k w ih =>
    rw [List.foldr_cons,List.map_cons,List.prod_cons,mul_assoc,act_mul]
    exact ih.reflect k

private theorem Holds.run (h : u.Holds v) (l : List (List ℤ)) :
    (Windows.run l u).Holds (act (matrixPath l) v) := by
  induction l with
  | nil => simpa [Windows.run,act,matrixPath] using h
  | cons w l ih =>
    change (w.foldr Windows.reflect ⟨(Windows.run l u).y,(Windows.run l u).x,(Windows.run l u).z⟩).Holds
      (act (((w.map atom).prod * swap) * matrixPath l) v)
    rw [act_mul]
    exact ih.segment w

def agrees (w : Window) (m : ℤ) : Bool :=
  decide (m ≤ w.n) && decide (w.a = (Window.mono m).read w.n) &&
    decide (w.b = (Window.mono m).read (w.n-1))

private theorem agrees_of_holds {w : Window} {m : ℤ} (h : w.Holds (T m)) :
    agrees w m = true := by
  have hm : m ≤ w.n := by
    by_contra! hlt
    exact (top_T m).nz ((top_T m).first.symm.trans (h.above m hlt))
  have h₁ := (Window.init m).read_eq w.n (show m-1 ≤ w.n by omega)
  have h₂ := (Window.init m).read_eq (w.n-1) (show m-1 ≤ w.n-1 by omega)
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hm,h.first.symm.trans h₁⟩,h.second.symm.trans h₂⟩

/-- A necessary integer test for any initial triple of monomial degrees. -/
def check (l : List (List ℤ)) (x y z : ℤ) : Bool :=
  let w := run l ⟨.mono x,.mono y,.mono z⟩
  agrees w.x x && agrees w.y y && agrees w.z z

theorem check_of_identity {l : List (List ℤ)} (he : matrixPath l = 1) (x y z : ℤ) :
    check l x y z = true := by
  have h : Holds ⟨.mono x,.mono y,.mono z⟩ ![T x,T y,T z] :=
    ⟨Window.init x,Window.init y,Window.init z⟩
  have ht := h.run l
  rw [he,show act 1 ![T x,T y,T z] = ![T x,T y,T z] by simp [act]] at ht
  simp only [check,Bool.and_eq_true]
  exact ⟨⟨agrees_of_holds ht.1,agrees_of_holds ht.2.1⟩,agrees_of_holds ht.2.2⟩

/-- Run the inverse product. Each atom and the swap are involutions. -/
def back (l : List (List ℤ)) (u : Windows) : Windows :=
  l.foldl (fun v w =>
    let r := w.foldl (fun s i => reflect i s) v
    ⟨r.y,r.x,r.z⟩) u

private theorem Holds.inverse_segment (h : u.Holds v) (w : List ℤ) :
    let r := w.foldl (fun s i => Windows.reflect i s) u
    Holds ⟨r.y,r.x,r.z⟩ (act ((w.map atom).prod * swap)⁻¹ v) := by
  induction w generalizing u v with
  | nil =>
    simp only [List.map_nil,List.prod_nil,one_mul,swap_inv]
    simpa using h.segment []
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc,_root_.mul_inv_rev,atom_inv,act_mul]
    exact ih (h.reflect i)

private theorem Holds.back (h : u.Holds v) (l : List (List ℤ)) :
    (Windows.back l u).Holds (act (matrixPath l)⁻¹ v) := by
  induction l generalizing u v with
  | nil => simpa [Windows.back,act,matrixPath] using h
  | cons w l ih =>
    have he : matrixPath (w::l) = ((w.map atom).prod * swap) * matrixPath l := by
      simp only [matrixPath,List.map_cons,List.prod_cons]
    rw [he,_root_.mul_inv_rev,act_mul]
    exact ih (h.inverse_segment w)

def compatible (a b : Window) : Bool :=
  let n := max a.n b.n
  decide (a.read n = b.read n) && decide (a.read (n-1) = b.read (n-1))

private theorem compatible_of_holds {a b : Window} {f : R}
    (h : a.Holds f) (g : b.Holds f) : compatible a b = true := by
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨(h.read_eq _ (by omega)).symm.trans (g.read_eq _ (by omega)),
    (h.read_eq _ (by omega)).symm.trans (g.read_eq _ (by omega))⟩

/-- Compare a prefix with the inverse suffix before cancellation can
accumulate over a full circuit. -/
def compareSplit (p q : List (List ℤ)) (x y z : ℤ) : Bool :=
  let u := Windows.mk (.mono x) (.mono y) (.mono z)
  let a := run p u
  let b := back q u
  compatible a.x b.x && compatible a.y b.y && compatible a.z b.z

theorem compare_of_identity {p q : List (List ℤ)} (he : matrixPath (p++q) = 1)
    (x y z : ℤ) : compareSplit p q x y z = true := by
  have eq : matrixPath p = (matrixPath q)⁻¹ := by
    rw [← mul_eq_one_iff_eq_inv]
    simpa only [matrixPath,List.map_append,List.prod_append] using he
  have h : Holds ⟨.mono x,.mono y,.mono z⟩ ![T x,T y,T z] :=
    ⟨Window.init x,Window.init y,Window.init z⟩
  have hp := h.run p
  have hq := h.back q
  rw [eq] at hp
  simp only [compareSplit,Bool.and_eq_true]
  exact ⟨⟨compatible_of_holds hp.1 hq.1,compatible_of_holds hp.2.1 hq.2.1⟩,
    compatible_of_holds hp.2.2 hq.2.2⟩

/-- For every cyclic cut compare every split on the vector (1,1,1). -/
def allSplits (l : List (List ℤ)) : Bool :=
  (List.range (l.length+1)).all fun i =>
    let v := l.drop i ++ l.take i
    (List.range (v.length+1)).all fun j => compareSplit (v.take j) (v.drop j) 0 0 0

theorem allSplits_of_identity {l : List (List ℤ)} (he : matrixPath l = 1) :
    allSplits l = true := by
  simp only [allSplits,List.all_eq_true]
  intro i _ j _
  apply compare_of_identity
  rw [List.take_append_drop]
  have h : matrixPath (l.take i ++ l.drop i) = 1 := by rw [List.take_append_drop,he]
  simp only [matrixPath,List.map_append,List.prod_append] at h ⊢
  exact mul_eq_one_comm.mp h

end Windows

theorem faithful_iff_splits :
    Faithful ↔ ∀ l, Reduced l → admissible l = true → Windows.allSplits l = true →
      matrixPath l ≠ 1 := by
  rw [faithful_iff_admissible]
  exact ⟨fun h l hr ha _ => h l hr ha,
    fun h l hr ha he => h l hr ha (Windows.allSplits_of_identity he) he⟩

end Burau4.TurnCollection
