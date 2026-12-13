import Proofs.TurnCollection

/-! A permutation representation certifies nontriviality of normalized paths.
A shifts the integer labels, S interchanges the two sides, and the edge
reflection inserts or deletes the label (0,false). -/
namespace Burau4.TurnCollection
open ReflectionWords TurnDegrees
noncomputable section

private abbrev Stack := List (ℤ × Bool)
private abbrev P := Equiv.Perm Stack
private def shiftBy (n : ℤ) (x : ℤ × Bool) := (n+x.1,x.2)
private def flipSide (x : ℤ × Bool) := (-x.1,!x.2)

private def shift (n : ℤ) : P where
  toFun := List.map (shiftBy n)
  invFun := List.map (shiftBy (-n))
  left_inv l := by simp [List.map_map,Function.comp_def,shiftBy]
  right_inv l := by simp [List.map_map,Function.comp_def,shiftBy]

private def flip : P where
  toFun := List.map flipSide
  invFun := List.map flipSide
  left_inv l := by simp [List.map_map,Function.comp_def,flipSide]
  right_inv l := by simp [List.map_map,Function.comp_def,flipSide]

private def base : ℤ × Bool := (0,false)

/-- Fix stacks starting with two copies of the base label. This extends
the toggle on reduced stacks to an involution on all stacks. -/
private def toggle (l : Stack) : Stack :=
  if l.head? = some base then
    if l.tail.head? = some base then l else l.tail
  else base::l

private theorem toggle_twice (l : Stack) : toggle (toggle l) = l := by
  cases l with
  | nil => rfl
  | cons x l =>
    by_cases h : x = base
    · subst x
      by_cases e : l.head? = some base <;> simp [toggle,e]
    · simp [toggle,h]

private def pushPop : P := ⟨toggle,toggle,toggle_twice,toggle_twice⟩

private theorem shift_pow (n : ℤ) : shift 1 ^ n = shift n := by
  induction n using Int.induction_on with
  | zero => ext l; simp [shift,shiftBy]
  | succ n ih =>
    rw [zpow_add,zpow_one,ih]
    ext l
    simp [shift,shiftBy,Function.comp_def,add_assoc]
  | pred n ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,ih]
    ext l
    simp [shift,shiftBy,Function.comp_def,add_assoc]

private theorem decoder :
    ∃ f : G →* P, f a = shift 1 ∧ f S = flip ∧ f edge = pushPop := by
  have hs : flip * flip = 1 := by ext l; simp [flip,flipSide,Function.comp_def]
  have hx : flip * shift 1 * flip = (shift 1)⁻¹ := by
    ext l
    simp [flip,shift,flipSide,shiftBy,Function.comp_def,add_comm]
  have hy : flip * (flip * pushPop) * flip = (flip * pushPop)⁻¹ := by
    rw [← mul_assoc,hs,one_mul,mul_inv_rev]
    rfl
  obtain ⟨f,ha,hb,hs'⟩ := lift_pair (shift 1) (flip * pushPop) flip hs hx hy
  refine ⟨f,ha,hs',?_⟩
  apply mul_left_cancel (a := flip)
  change f S = flip at hs'
  rw [← hs',← map_mul,SE,hb,hs']

private theorem push_letter {f : G →* P} (ha : f a = shift 1) (he : f edge = pushPop)
    (n : ℤ) (l : Stack) (h : l.head? ≠ some (n,false)) :
    f (letter n) l = (n,false)::l := by
  rw [letter,map_mul,map_mul,map_zpow,map_zpow,ha,he,shift_pow,shift_pow]
  have hn : (l.map (shiftBy (-n))).head? ≠ some base := by
    cases l with
    | nil => simp
    | cons x l =>
      obtain ⟨k,b⟩ := x
      simp [shiftBy,base] at h ⊢
      intro hk
      apply h
      omega
  change (toggle (l.map (shiftBy (-n)))).map (shiftBy n) = _
  rw [toggle,ite_eq_right hn]
  simp [shiftBy,base,Function.comp_def]

private theorem push_segment {f : G →* P} (ha : f a = shift 1) (he : f edge = pushPop)
    (n : ℤ) (v : List ℤ) (hc : (n::v).IsChain (· ≠ ·))
    (l : Stack) (h : ∀ i, l.head? ≠ some (i,false)) :
    ∃ r, f (segment (n::v)) l = (n,false)::r := by
  induction v generalizing n with
  | nil =>
    refine ⟨l,?_⟩
    rw [seg_cons,seg_nil,mul_one,push_letter ha he n l (h n)]
  | cons m v ih =>
    obtain ⟨hne,hv⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨r,hr⟩ := ih m hv
    rw [seg_cons,map_mul,Equiv.Perm.mul_apply,hr]
    exact ⟨_,push_letter ha he _ _ (by simp [Ne.symm hne])⟩

def Reduced (l : List (List ℤ)) : Prop :=
  ∀ w ∈ l, w ≠ [] ∧ w.IsChain (· ≠ ·)

theorem path_ne_one (l : List (List ℤ)) (hr : Reduced l) (hn : l ≠ []) : path l ≠ 1 := by
  obtain ⟨f,ha,hs,he⟩ := decoder
  suffices hh : ∃ n r, f (path l) [] = (n,false)::r by
    obtain ⟨n,r,e⟩ := hh
    intro h
    simp [h] at e
  induction l with
  | nil => contradiction
  | cons w l ih =>
    have h : ∀ i, (flip (f (path l) [])).head? ≠ some (i,false) := by
      by_cases hl : l = []
      · simp [hl,flip]
      obtain ⟨n,r,e⟩ := ih (fun x hx => hr x (by simp [hx])) hl
      simp [e,flip,flipSide]
    obtain ⟨hw,hc⟩ := hr w (by simp)
    obtain ⟨n,v,rfl⟩ := List.exists_cons_of_ne_nil hw
    rw [path_cons,map_mul,map_mul,hs,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    exact ⟨n,push_segment ha he n v hc _ h⟩

/-- Only integral matrices occur in this test. Each list gives the successive
conjugating exponents of the edge reflection, followed by one swap. -/
def matrixPath (l : List (List ℤ)) : Mˣ :=
  (l.map fun w => (w.map atom).prod * NormalizedReflectionFrame.swap).prod

theorem rep_path (l : List (List ℤ)) : rep (path l) = matrixPath l := by
  simp [path,segment,matrixPath,map_list_prod,List.map_map,Function.comp_def]

theorem unfaithful_of_path (l : List (List ℤ)) (hr : Reduced l)
    (hn : l ≠ []) (h : matrixPath l = 1) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  rw [← rep_path] at h
  obtain ⟨w,hw,hk⟩ := extended_kernel h
  refine ⟨foldFree w,?_,hk⟩
  intro e
  have ew : w = 1 := foldFree_injective (e.trans (map_one foldFree).symm)
  exact path_ne_one l hr hn (by rw [hw,ew,map_one])

end
end Burau4.TurnCollection
