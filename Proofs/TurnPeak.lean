import Proofs.TurnWindow

/-! A maximum principle for cyclic products of arbitrary length.
Measure the last coordinate at each cut with a rational offset.
If the product is the identity, the last coordinates at the possible
maxima determine the entire starting vector. -/
namespace Burau4.TurnCollection.Peak
open LaurentPolynomial TurnDegrees NormalizedReflectionFrame Matrix
noncomputable section

private def deg (f : R) : WithBot ℚ := f.degree.map (Int.castRingHom ℚ)

private theorem deg_bot {f : R} : deg f = ⊥ ↔ f = 0 := by
  rw [deg,WithBot.map_eq_bot_iff,degree_eq_bot_iff]

private theorem deg_mul {x : R} {h l : ℤ} (hx : Ends x h l) (y : R) :
    deg (x*y) = ↑(h : ℚ) + deg y := by
  rw [deg,ReflectionSupport.degree_mul,hx.hi,WithBot.map_add,WithBot.map_coe]
  rfl

private theorem deg_add (x y : R) : deg (x+y) ≤ max (deg x) (deg y) := by
  have hm : Monotone (WithBot.map (Int.castRingHom ℚ)) := by
    intro a b hab
    cases a using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe a =>
      cases b using WithBot.recBotCoe with
      | bot => simp at hab
      | coe b =>
        rw [WithBot.map_coe, WithBot.map_coe, WithBot.coe_le_coe]
        exact Int.cast_le.mpr (WithBot.coe_le_coe.mp hab)
  unfold deg
  rw [← hm.map_max]
  exact hm (ReflectionSupport.degree_add_le x y)

private theorem deg_neg (x : R) : deg (-x) = deg x := by
  simp only [deg,ReflectionSupport.degree_eq,AddMonoidAlgebra.supDegree_neg]

/-- At the maximum allowed degree of z, the other input of the
plane must attain exactly the corresponding shifted bound. -/
private theorem match_input {x z w c e : R} {i j H L : ℤ} {m : ℚ}
    (hc : Ends c (H-i) (L-1+i)) (he : Ends e (H-i+j) (L+i-j))
    (hw : w=c*x+e*z) (hlo : deg w < ↑((H-i+j : ℤ) + m))
    (hz : deg z ≤ ↑m) :
    deg x ≤ ↑(m+j) ∧ (deg z = ↑m ↔ deg x = ↑(m+j)) := by
  let b := ((H-i+j : ℤ) : ℚ) + m
  have hz' : deg (e*z) ≤ ↑b := by
    rw [deg_mul he,show b = ((H-i+j : ℤ) : ℚ)+m from rfl,WithBot.coe_add]
    exact add_le_add_right hz _
  have hx : deg (c*x) ≤ ↑b := by
    have h := deg_add w (-(e*z))
    rw [deg_neg,show w + -(e*z) = c*x by rw [hw,add_neg_cancel_right]] at h
    exact h.trans (max_le hlo.le hz')
  have hh : deg (c*x) = ↑((H-i : ℤ) : ℚ) + deg x := deg_mul hc x
  have hb : b = ((H-i : ℤ) : ℚ)+(m+j) := by unfold b; push_cast; ring
  refine ⟨?_,?_,?_⟩
  · rw [hh,hb,WithBot.coe_add,WithBot.add_le_add_iff_left WithBot.coe_ne_bot] at hx
    exact hx
  · intro hm
    have h := deg_add w (-(c*x))
    rw [deg_neg,show w + -(c*x) = e*z by rw [hw,add_comm (c*x),add_neg_cancel_right],
      deg_mul he,hm,← WithBot.coe_add] at h
    have eq : deg (c*x) = ↑b := le_antisymm hx ((le_max_iff.mp h).resolve_left (not_le.mpr hlo))
    rw [hh,hb,WithBot.coe_add] at eq
    exact le_antisymm
      ((WithBot.add_le_add_iff_left WithBot.coe_ne_bot).mp eq.le)
      ((WithBot.add_le_add_iff_left WithBot.coe_ne_bot).mp eq.ge)
  · intro hm
    have h := deg_add w (-(e*z))
    rw [deg_neg,show w + -(e*z) = c*x by rw [hw,add_neg_cancel_right],hh,hm,
      ← WithBot.coe_add,← hb] at h
    have eq : deg (e*z) = ↑b := le_antisymm hz' ((le_max_iff.mp h).resolve_left (not_le.mpr hlo))
    rw [deg_mul he,show b = ((H-i+j : ℤ) : ℚ)+m from rfl,WithBot.coe_add] at eq
    exact le_antisymm hz ((WithBot.add_le_add_iff_left WithBot.coe_ne_bot).mp eq.ge)

private theorem block_profile (w : List ℤ) (hn : w ≠ []) (hc : w.IsChain (· ≠ ·)) :
    ∃ b : Sharp, b.X = (w.map atom).prod ∧
      (⟨b.i,b.j,b.H,b.L⟩ : Profile) = profile w := by
  induction w with
  | nil => contradiction
  | cons i l ih =>
    cases l with
    | nil => exact ⟨sharpSingle i,by simp [sharpSingle,TurnDegrees.single],rfl⟩
    | cons j l =>
      obtain ⟨hne,hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨b,hb,hp⟩ := ih (by simp) hc
      have hj : (profile (j::l)).i = j := by cases l <;> rfl
      have hi : b.i = j := (congrArg Profile.i hp).trans hj
      refine ⟨sharpJoin (sharpSingle i) b (show i ≠ b.i by rwa [hi]),?_,?_⟩
      · change atom i * b.X = _
        simp only [hb,List.map_cons,List.prod_cons]
      · subst j
        rw [profile,← hp]
        rfl

private abbrev Vec := Fin 3 → R

private theorem turn_coords (b : Sharp) (x y : Vec) (h : y = b.step.val *ᵥ x) :
    y 0 = x 1 ∧
    y 2 = b.X.val 2 1 * x 0 + b.X.val 2 2 * x 2 ∧
    x 2 = b.X⁻¹.val 2 1 * y 1 + b.X⁻¹.val 2 2 * y 2 := by
  have inv : x = b.step⁻¹.val *ᵥ y := by
    rw [h,mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec]
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  refine ⟨?_,?_,?_⟩
  · simp [h,Sharp.step,turn_val,dotProduct,Fin.sum_univ_three]
  · simp [h,Sharp.step,turn_val,dotProduct,Fin.sum_univ_three]
  · conv_lhs => rw [inv,Sharp.step,turn,_root_.mul_inv_rev,swap_inv,Units.val_mul,b.back.shape,hs]
    simp [mulVec,dotProduct,Fin.sum_univ_three]

variable (l : List (List ℤ)) [NeZero l.length]

def info (i : Fin l.length) := profile l[i.val]
private def frame (i : Fin l.length) := matrixPath (l.drop (i.val+1))
private def state (v : Vec) (i : Fin l.length) := (frame l i).val *ᵥ v

private theorem drop_prev (i : Fin l.length) (he : matrixPath l = 1) :
    frame l (i-1) = matrixPath (l.drop i.val) := by
  unfold frame
  by_cases hi : i = 0
  · rw [hi,zero_sub,Fin.val_zero,List.drop_zero,he]
    have hn (n : ℕ) [NeZero n] : (-1 : Fin n).val + 1 = n := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rw [Fin.coe_neg_one]
    rw [hn,List.drop_length]
    simp [matrixPath]
  · rw [Fin.val_sub_one_of_ne_zero hi,Nat.sub_add_cancel]
    exact Nat.one_le_iff_ne_zero.mpr (fun e => hi (Fin.ext e))

private theorem step_at (hr : Reduced l) (he : matrixPath l = 1) (v : Vec)
    (i : Fin l.length) :
    ∃ b : Sharp, (⟨b.i,b.j,b.H,b.L⟩ : Profile) = info l i ∧
      state l v (i-1) = b.step.val *ᵥ state l v i := by
  obtain ⟨hn,hc⟩ := hr _ (List.getElem_mem i.isLt)
  obtain ⟨b,hb,hp⟩ := block_profile _ hn hc
  refine ⟨b,hp,?_⟩
  unfold state
  rw [drop_prev l i he,List.drop_eq_getElem_cons i.isLt,mulVec_mulVec,← Units.val_mul]
  simp only [frame,matrixPath,List.map_cons,List.prod_cons,Sharp.step,turn,hb]

private theorem some_z (hr : Reduced l) (he : matrixPath l = 1) {v : Vec} (hv : v ≠ 0) :
    ∃ i, state l v i 2 ≠ 0 := by
  by_contra! h
  have hx (i : Fin l.length) : state l v i 0 = 0 := by
    obtain ⟨b,_,hb⟩ := step_at l hr he v i
    have e := (turn_coords b _ _ hb).2.1
    rw [h,h,mul_zero,add_zero,eq_comm,mul_eq_zero] at e
    exact e.resolve_left (by
      intro hz
      have hh := b.plane.c.hi
      rw [hz,degree_zero] at hh
      exact WithBot.coe_ne_bot hh.symm)
  obtain ⟨b,_,hb⟩ := step_at l hr he v 0
  have hy := (turn_coords b _ _ hb).1.symm.trans (hx _)
  have hz : state l v 0 = 0 := by
    funext j
    fin_cases j
    · exact hx _
    · exact hy
    · exact h _
  apply hv
  have hi := congrArg (fun x : Vec => (frame l 0)⁻¹.val *ᵥ x) hz
  change (frame l 0)⁻¹.val *ᵥ ((frame l 0).val *ᵥ v) = _ at hi
  rw [mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec] at hi
  simpa using hi

end

/-- At cut i, just to the right of turn i, allow an extra p i degrees.
The two strict inequalities are the outward growth estimates for the
turn and its inverse. -/
def Allowed (l : List (List ℤ)) [NeZero l.length] (p : Fin l.length → ℚ) : Prop :=
  ∀ i, p (i-1) < p i + (info l i).L ∧ p i < p (i-1) + (info l i).H

noncomputable section
variable (l : List (List ℤ)) [NeZero l.length] (p : Fin l.length → ℚ)

private theorem bounds (hr : Reduced l) (he : matrixPath l = 1) (ha : Allowed l p)
    (v : Vec) (m : ℚ) (hm : ∀ i, deg (state l v i 2) ≤ ↑(m + p i)) (i : Fin l.length) :
    state l v (i-1) 0 = state l v i 1 ∧
    (deg (state l v i 0) ≤ ↑(m + p i + (info l i).j) ∧
      (deg (state l v i 2) = ↑(m + p i) ↔
        deg (state l v i 0) = ↑(m + p i + (info l i).j))) ∧
    (deg (state l v (i-1) 1) ≤ ↑(m + p (i-1) + (info l i).i) ∧
      (deg (state l v (i-1) 2) = ↑(m + p (i-1)) ↔
        deg (state l v (i-1) 1) = ↑(m + p (i-1) + (info l i).i))) := by
  obtain ⟨b,hb,hstep⟩ := step_at l hr he v i
  obtain ⟨hs,hf,hrv⟩ := turn_coords b _ _ hstep
  have a := ha i
  rw [← hb] at a ⊢
  change p (i-1) < p i + b.L ∧ p i < p (i-1) + b.H at a
  refine ⟨hs,match_input b.plane.c b.plane.e hf ?_ (hm i),
    match_input b.back.c b.back.e hrv ?_ (hm (i-1))⟩
  · rw [b.front.balance]
    exact (hm _).trans_lt (WithBot.coe_lt_coe.mpr (by linarith [a.1]))
  · rw [b.rear.balance]
    exact (hm _).trans_lt (WithBot.coe_lt_coe.mpr (by linarith [a.2]))

end

variable (l : List (List ℤ)) [NeZero l.length] (p : Fin l.length → ℚ) (r : Fin l.length → ℤ)

/-- The two bounds on the same coordinate between turns i and i+2. -/
def left (i : Fin l.length) : ℚ := p i + (info l i).j
def right (i : Fin l.length) : ℚ := p (i+1) + (info l (i+1+1)).i

/-- Where a maximum can occur, breaking ties by the priority r. -/
def possible (i : Fin l.length) : Bool :=
  decide (left l p i ≤ right l p i ∧
    (left l p i = right l p i → r (i+1) ≤ r i) ∧
    right l p (i-1) ≤ left l p (i-1) ∧
    (left l p (i-1) = right l p (i-1) → r (i-1) ≤ r i))

def peaks := Finset.univ.filter (fun i => possible l p r i = true)

noncomputable section

private def Full (v : Vec) (m : ℚ) (i : Fin l.length) :=
  deg (state l v i 2) = ↑(m + p i)

private theorem edge (hr : Reduced l) (he : matrixPath l = 1) (ha : Allowed l p)
    (v : Vec) (m : ℚ) (hm : ∀ i, deg (state l v i 2) ≤ ↑(m + p i)) (i : Fin l.length) :
    (Full l p v m i → left l p i ≤ right l p i) ∧
    (Full l p v m (i+1) → right l p i ≤ left l p i) ∧
    (left l p i = right l p i → (Full l p v m i ↔ Full l p v m (i+1))) := by
  have b := bounds l p hr he ha v m hm
  obtain ⟨x,hx⟩ := (b i).2.1
  obtain ⟨y,hy⟩ := (b (i+1+1)).2.2
  have hs := (b (i+1)).1
  rw [add_sub_cancel_right] at hs
  simp only [add_sub_cancel_right,← hs] at y hy
  have hl : m + p i + (info l i).j = m + left l p i := (add_assoc _ _ _)
  have ht : m + p (i+1) + (info l (i+1+1)).i = m + right l p i := (add_assoc _ _ _)
  rw [hl] at x hx
  rw [ht] at y hy
  refine ⟨fun hi => ?_,fun hi => ?_,fun h => ?_⟩
  · rw [hx.mp hi,WithBot.coe_le_coe] at y
    exact le_of_add_le_add_left y
  · rw [hy.mp hi,WithBot.coe_le_coe] at x
    exact le_of_add_le_add_left x
  · unfold Full
    rw [hx,hy,h]

private theorem maximum {v : Vec} (hz : ∃ i, state l v i 2 ≠ 0) :
    ∃ (m : ℚ) (i : Fin l.length), (∀ j, deg (state l v j 2) ≤ ↑(m + p j)) ∧
      Full l p v m i ∧ ∀ j, Full l p v m j → r j ≤ r i := by
  let s := fun i => deg (state l v i 2) + ↑(-p i)
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_max_image s Finset.univ_nonempty
  have hn : s k ≠ ⊥ := by
    obtain ⟨t,ht⟩ := hz
    intro h
    have hh := hk t (Finset.mem_univ _)
    rw [h,le_bot_iff] at hh
    obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (mt deg_bot.mp ht)
    unfold s at hh
    rw [← hu,← WithBot.coe_add] at hh
    exact WithBot.coe_ne_bot hh
  obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp hn
  have aux (j : Fin l.length) : s j ≤ ↑m ↔ deg (state l v j 2) ≤ ↑(m + p j) := by
    rw [← WithBot.add_le_add_iff_right (z := (p j : WithBot ℚ)) WithBot.coe_ne_bot]
    simp [s,← WithBot.coe_add,add_assoc]
  have hu (j : Fin l.length) : deg (state l v j 2) ≤ ↑(m + p j) :=
    (aux j).mp ((hk j (Finset.mem_univ _)).trans hm.ge)
  classical
  have hf : Full l p v m k := by
    unfold Full
    rw [WithBot.coe_add,hm]
    simp [s,← WithBot.coe_add,add_assoc]
  let t := Finset.univ.filter (Full l p v m)
  obtain ⟨i,hi,hr⟩ := t.exists_max_image r ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
  exact ⟨m,i,hu,(Finset.mem_filter.mp hi).2,fun j hj =>
    hr j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

/-- For every nonzero starting vector a possible peak sees a nonzero
last coordinate. Equivalently, the indicated rows have trivial joint kernel. -/
theorem detects (hr : Reduced l) (he : matrixPath l = 1) (ha : Allowed l p)
    (v : Fin 3 → R) (hv : v ≠ 0) :
    ∃ i ∈ peaks l p r, ((matrixPath (l.drop (i.val+1))).val *ᵥ v) 2 ≠ 0 := by
  obtain ⟨m,i,hm,hi,ht⟩ := maximum l p r (some_z l hr he hv)
  have e := edge l p hr he ha v m hm i
  have f := edge l p hr he ha v m hm (i-1)
  rw [sub_add_cancel] at f
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true ?_⟩,?_⟩
  · exact ⟨e.1 hi,fun h => ht _ ((e.2.2 h).mp hi),f.2.1 hi,
      fun h => ht _ ((f.2.2 h).mpr hi)⟩
  · change state l v i 2 ≠ 0
    exact fun h => WithBot.coe_ne_bot (hi.symm.trans (deg_bot.mpr h))

/-- Over the Laurent ring two prescribed last coordinates can be
annihilated simultaneously. Use the first frame as a basis. -/
private theorem two_zeros (A B : Mˣ) :
    ∃ v : Vec, v ≠ 0 ∧ (A.val *ᵥ v) 2 = 0 ∧ (B.val *ᵥ v) 2 = 0 := by
  let C := B.val * A⁻¹.val
  have h : ∃ w : Vec, w ≠ 0 ∧ w 2 = 0 ∧ (C *ᵥ w) 2 = 0 := by
    by_cases ha : C 2 0 = 0
    · refine ⟨![1,0,0],fun h => ?_,rfl,by simp [mulVec,dotProduct,Fin.sum_univ_three,ha]⟩
      exact one_ne_zero (congrFun h 0 : (1:R) = 0)
    · refine ⟨![-C 2 1,C 2 0,0],fun h => ha (congrFun h 1),rfl,?_⟩
      simp [mulVec,dotProduct,Fin.sum_univ_three,mul_comm]
  obtain ⟨w,hn,hw,he⟩ := h
  have e : A.val *ᵥ (A⁻¹.val *ᵥ w) = w := by
    rw [mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mulVec]
  refine ⟨A⁻¹.val *ᵥ w,?_,by rw [e,hw],by rw [mulVec_mulVec]; exact he⟩
  intro hz
  rw [hz,mulVec_zero] at e
  exact hn e.symm

/-- At every allowed choice of rational offsets and priorities, a
closed reduced path must have at least three possible maxima. -/
theorem three_peaks (hr : Reduced l) (he : matrixPath l = 1) (ha : Allowed l p) :
    2 < (peaks l p r).card := by
  have more (i j : Fin l.length) : ∃ k ∈ peaks l p r, i ≠ k ∧ j ≠ k := by
    obtain ⟨v,hv,hi,hj⟩ := two_zeros (frame l i) (frame l j)
    obtain ⟨k,hk,hz⟩ := detects l p r hr he ha v hv
    exact ⟨k,hk,fun h => hz (h ▸ hi),fun h => hz (h ▸ hj)⟩
  obtain ⟨a,ha,_⟩ := more 0 0
  obtain ⟨b,hb,hab,_⟩ := more a a
  obtain ⟨c,hc,hac,hbc⟩ := more a b
  exact Finset.two_lt_card.mpr ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩

/-- Prescribe two zeros of the last coordinate. The same intervening
coordinate x is seen by a plane and the inverse plane two turns later. -/
theorem killed_pair (hr : Reduced l) (he : matrixPath l = 1) (u w : Fin l.length) :
    ∃ z x : Fin l.length → R, (∃ i, z i ≠ 0) ∧ z u = 0 ∧ z w = 0 ∧
      ∀ i, let B := ((l.get i).map atom).prod
           let D := ((l.get (i+1+1)).map atom).prod
           z (i-1) = B.val 2 1 * x i + B.val 2 2 * z i ∧
           z (i+1+1) = D⁻¹.val 2 1 * x i + D⁻¹.val 2 2 * z (i+1) := by
  obtain ⟨v,hv,hu,hw⟩ := two_zeros (frame l u) (frame l w)
  refine ⟨fun i => state l v i 2,fun i => state l v i 0,some_z l hr he hv,hu,hw,?_⟩
  have hc (i : Fin l.length) :
      let B := ((l.get i).map atom).prod
      state l v (i-1) 0 = state l v i 1 ∧
      state l v (i-1) 2 = B.val 2 1 * state l v i 0 + B.val 2 2 * state l v i 2 ∧
      state l v i 2 = B⁻¹.val 2 1 * state l v (i-1) 1 + B⁻¹.val 2 2 * state l v (i-1) 2 := by
    obtain ⟨hn,hs⟩ := hr _ (l.get_mem i)
    obtain ⟨b,hb,_⟩ := block_profile _ hn hs
    have hh : state l v (i-1) = b.step.val *ᵥ state l v i := by
      unfold state
      rw [drop_prev l i he,List.drop_eq_getElem_cons i.isLt,mulVec_mulVec,← Units.val_mul]
      simp only [frame,matrixPath,List.map_cons,List.prod_cons,Sharp.step,turn,hb,List.get_eq_getElem]
    simpa only [hb] using turn_coords b _ _ hh
  intro i
  refine ⟨(hc i).2.1,?_⟩
  have hy := (hc (i+1)).1
  have hz := (hc (i+1+1)).2.2
  rw [add_sub_cancel_right] at hy hz
  rwa [← hy] at hz

end
end Burau4.TurnCollection.Peak
