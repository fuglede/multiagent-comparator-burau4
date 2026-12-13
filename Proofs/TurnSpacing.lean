import Proofs.TurnRecovery

/-! Whole runs of ties can be resolved indefinitely. An identity requires
an interaction between sites at distance one or two. -/
namespace Burau4.TurnCollection.Interior

def Drop (s : Site) : Prop := s.gap = 0 ∧ s.sign = -1

def Adjacent (s t : Site) : Prop :=
  (s.gap ≤ 0 ∧ t.gap ≤ 0 ∧ ¬ (Drop s ∧ Drop t)) ∨
    (Drop s ∧ t.gap = 1) ∨ (s.gap = 1 ∧ Drop t)

/-- A gap of two with negative sign and no singleton correction. -/
def Bridge (s : Site) : Prop := s.gap = 2 ∧ s.sign = -1 ∧ s.single = false

def Close (l : List Site) : Prop :=
  (∃ p q s t, l = p ++ s::t::q ∧ Adjacent s t) ∨
  (∃ p q s t u, l = p ++ s::t::u::q ∧ Drop s ∧ Drop u ∧ Bridge t)

private def Sound (s : Site) := s.sign*s.sign = 1 ∧ 0 < s.k

private theorem sound (l : List (List ℤ)) (hr : Reduced l) : ∀ s ∈ sites l, Sound s := by
  have hp (w : List ℤ) (hn : w ≠ []) : 0 < ratio w := by
    induction w with
    | nil => contradiction
    | cons i l ih =>
      cases l with
      | nil => exact Int.zero_lt_one
      | cons j l =>
        have := ih (by simp)
        rw [ratio]
        split <;> omega
  induction l with
  | nil => simp [sites]
  | cons a l ih =>
    match l with
    | [] | [_] => simp [sites]
    | b::c::l =>
      rw [sites]
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · exact ⟨sgn_sq b,hp _ (hr b (by simp)).1⟩
      · exact ih (fun w hw => hr _ (List.mem_cons_of_mem _ hw)) _ hs

private def Stable (x : Summary) :=
  x.diff = 0 ∧ x.prev = x.lead ∧ x.synced = true

private def Ready (x : Summary) := ∃ d : ℤ, x.det = some d ∧ 0 ≤ d

/-- A string of negative-sign ties cycles through these three cases. -/
private def Phase (x : Summary) :=
  (x.diff = -1 ∧ x.synced = false ∧ 0 < x.lead*x.prev) ∨
  (x.diff = 1 ∧ x.synced = true ∧ x.lead*x.prev < 0) ∨
  (Stable x ∧ Ready x)

private def Rules (l : List Site) (x : Summary) : Prop :=
  x.lead ≠ 0 ∧ x.prev ≠ 0 ∧ -1 ≤ x.diff ∧
  (l = [] → Stable x ∧ x.det = some 0) ∧
  ∀ s t, l = s::t →
    (¬ Drop s → 0 ≤ x.diff ∧ x.synced = true) ∧
    (0 < s.gap → Stable x) ∧
    (2 ≤ s.gap → (∀ a b, t = a::b → Drop a → ¬ Bridge s) → Ready x) ∧
    (Drop s → Phase x)

private theorem warm {l : List Site} {x : Summary} (h : Rules l x)
    (ht : ∀ a b, l = a::b → ¬ Drop a) : 0 ≤ x.diff ∧ x.synced = true := by
  cases l with
  | nil =>
    have hh := (h.2.2.2.1 rfl).1
    exact ⟨hh.1.ge,hh.2.2⟩
  | cons a l => exact (h.2.2.2.2 a l rfl).1 (ht _ _ rfl)

private theorem safe_pos {s : Site} {l : List Site} {x : Summary} (h : Rules l x)
    (hn : ¬ Close (s::l)) (hs : 0 < s.gap) (hv : Sound s) :
    ∃ y, step s x = some y ∧ Rules (s::l) y := by
  have hq : 0 < s.gap+x.diff := by
    have := h.2.2.1
    by_cases he : s.gap = 1
    · have h' := warm h (by
        rintro a b rfl ha
        exact hn (Or.inl ⟨[],b,s,a,rfl,Or.inr (Or.inr ⟨he,ha⟩)⟩))
      omega
    · omega
  have e : leadAt s (s.gap+x.diff) x.lead x.prev = x.lead := by
    simp [leadAt,hq.ne',not_lt.mpr hq.le]
  simp only [step,e,ite_eq_right h.1,max_eq_right (neg_nonpos.mpr hq.le)]
  refine ⟨_,rfl,h.1,h.1,show (-1:ℤ) ≤ 0 by decide,by simp,?_⟩
  rintro a b he
  cases he
  refine ⟨fun _ => ⟨le_rfl,rfl⟩,fun _ => ⟨rfl,rfl,rfl⟩,?_,fun hd => (hs.ne' hd.1).elim⟩
  intro hs' ht
  by_cases hh : ∀ a b, l = a::b → ¬ Drop a
  · obtain ⟨hg,hy⟩ := warm h hh
    exact ⟨0,by simp [update,hy,show 1 < s.gap+x.diff by omega],le_rfl⟩
  push Not at hh
  obtain ⟨a,b,rfl,ha⟩ := hh
  rcases (h.2.2.2.2 a b rfl).2.2.2 ha with ⟨hd,hy,hp⟩ | ⟨hd,hy,_⟩ | ⟨hu,_⟩
  case inr.inl => exact ⟨0,by simp [update,hy,show 1 < s.gap+x.diff by omega],le_rfl⟩
  case inr.inr =>
    have := hu.1
    exact ⟨0,by simp [update,hu.2.2,show 1 < s.gap+x.diff by omega],le_rfl⟩
  have hn := ht a b rfl ha
  simp only [Ready,update,hy,hd,Bool.false_eq_true,↓reduceIte,
    ite_eq_left (show 0 < s.gap + -1 by omega),Option.some.injEq,exists_eq_left']
  by_cases he : 1 < s.gap + -1
  · rw [ite_eq_left he]
    cases s.single <;> simp [hp.le]
  rw [ite_eq_right he]
  rcases sq_eq_one_iff.mp (show s.sign ^ 2 = 1 by rw [sq,hv.1]) with e|e
  · cases s.single <;> simp [e,mul_comm x.prev x.lead,hp.le]
  · have hh : s.single = true := by
      by_contra! h'
      exact hn ⟨by omega,e,by simpa using h'⟩
    simp [e,hh,mul_comm x.prev x.lead]

private theorem quotient_pos (e k p : ℤ) (he : 0 ≤ e) (hk : 0 < k) (hp : p ≠ 0) :
    0 < ((e+k*p*p)/p)*p := by
  rw [Int.add_mul_ediv_right _ _ hp]
  rcases lt_or_gt_of_ne hp with h|h
  · have hh := Int.ediv_nonneg he (neg_nonneg.mpr h.le)
    rw [Int.ediv_neg] at hh
    exact mul_pos_of_neg_of_neg (add_neg_of_nonpos_of_neg (by omega)
      (mul_neg_of_pos_of_neg hk h)) h
  · exact mul_pos (add_pos_of_nonneg_of_pos (Int.ediv_nonneg he h.le) (mul_pos hk h)) h

private theorem drop_rules {s : Site} {l : List Site} {x : Summary} (hd : Drop s)
    (hu : x.lead ≠ 0) (hv : x.prev ≠ 0) (hp : Phase x) : Rules (s::l) x := by
  have hn : -1 ≤ x.diff := by
    rcases hp with ⟨h,_⟩|⟨h,_⟩|⟨⟨h,_⟩,_⟩ <;> omega
  refine ⟨hu,hv,hn,by simp,?_⟩
  rintro a b he
  cases he
  have := hd.1
  exact ⟨fun h => (h hd).elim,by intro; omega,by intro; omega,fun _ => hp⟩

private theorem next_phase {s : Site} {l : List Site} {x : Summary} (h : Rules l x)
    (hd : Drop s) (hv : Sound s) (hx : Phase x) :
    ∃ y, step s x = some y ∧ Rules (s::l) y := by
  rcases hx with ⟨hr,_,hp⟩ | ⟨hr,hy,hp⟩ | ⟨hu,e,he,hp⟩
  · have hl : leadAt s (s.gap+x.diff) x.lead x.prev = -x.prev := by
      simp [leadAt,hd.1,hd.2,hr]
    have hn := neg_ne_zero.mpr h.2.1
    simp only [step,hl,ite_eq_right hn]
    refine ⟨_,rfl,drop_rules hd hn h.1 (Or.inr (Or.inl ⟨?_,rfl,?_⟩))⟩
    · simp [hd.1,hr]
    · simpa [mul_comm] using hp
  · have hl : leadAt s (s.gap+x.diff) x.lead x.prev = x.lead := by
      simp [leadAt,hd.1,hr]
    simp only [step,hl,ite_eq_right h.1]
    refine ⟨_,rfl,drop_rules hd h.1 h.1 (Or.inr (Or.inr ⟨?_,?_⟩))⟩
    · simp [Stable,hd.1,hr]
    · exact ⟨-(x.lead*x.prev),by simp [update,hr,hy,hd.1,hd.2,mul_comm],by omega⟩
  · have hq : 0 < ((e-s.sign*s.k*x.prev*x.prev) / x.prev)*x.lead := by
      rw [hd.2,neg_one_mul,neg_mul,neg_mul,sub_neg_eq_add,← hu.2.1]
      exact quotient_pos _ _ _ hp hv.2 h.2.1
    have hnz := left_ne_zero_of_mul (ne_of_gt hq)
    have hl : leadAt s (s.gap+x.diff) x.lead x.prev = 0 := by
      simp [leadAt,hd.1,hd.2,hu.1,hu.2.1]
    simp only [step,hl,↓reduceIte,he,bind,Option.bind,ite_eq_right hnz]
    exact ⟨_,rfl,drop_rules hd hnz h.1 (Or.inl ⟨rfl,rfl,hq⟩)⟩

private theorem safe_nonpos {s : Site} {l : List Site} {x : Summary} (h : Rules l x)
    (hn : ¬ Close (s::l)) (hs : s.gap ≤ 0) (hv : Sound s) :
    ∃ y, step s x = some y ∧ Rules (s::l) y := by
  by_cases hd : Drop s
  · apply next_phase h hd hv
    cases l with
    | nil =>
      obtain ⟨hu,he⟩ := h.2.2.2.1 rfl
      exact Or.inr (Or.inr ⟨hu,0,he,le_rfl⟩)
    | cons a l =>
      have hh : ¬ Adjacent s a := fun e => hn (Or.inl ⟨[],l,s,a,rfl,e⟩)
      obtain ⟨_,hu,hr,hp⟩ := h.2.2.2.2 a l rfl
      by_cases ha : Drop a
      · exact hp ha
      have h₀ : 0 < a.gap := lt_of_not_ge
        (fun e => hh (Or.inl ⟨hs,e,fun h => ha h.2⟩))
      have h₁ : a.gap ≠ 1 := fun e => hh (Or.inr (Or.inl ⟨hd,e⟩))
      refine Or.inr (Or.inr ⟨hu h₀,hr (by omega) ?_⟩)
      rintro b c rfl hb hbr
      exact hn (Or.inr ⟨[],c,s,a,b,rfl,hd,hb,hbr⟩)
  · have hu : Stable x := by
      cases l with
      | nil => exact (h.2.2.2.1 rfl).1
      | cons a l =>
        apply (h.2.2.2.2 a l rfl).2.1
        by_contra! ha
        exact hn (Or.inl ⟨[],l,s,a,rfl,Or.inl ⟨hs,ha,fun h => hd h.1⟩⟩)
    have hc : s.sign ≠ 0 := by intro he; have := hv.1; simp [he] at this
    have hl : leadAt s (s.gap+x.diff) x.lead x.prev ≠ 0 := by
      rw [hu.1,add_zero,leadAt]
      rcases hs.eq_or_lt with he|he
      · have : s.sign = 1 := (sq_eq_one_iff.mp
          (show s.sign ^ 2 = 1 by rw [sq,hv.1])).resolve_right (fun k => hd ⟨he,k⟩)
        simp [he,this,hu.2.1,h.1]
      · simp [he,mul_ne_zero hc h.2.1]
    simp only [step,ite_eq_right hl]
    refine ⟨_,rfl,hl,h.1,le_trans (by decide : (-1:ℤ) ≤ 0) (le_max_right _ _),by simp,?_⟩
    rintro a b he
    cases he
    exact ⟨fun _ => ⟨le_max_right _ _,rfl⟩,fun h => (hs.not_gt h).elim,by intro; omega,fun he => (hd he).elim⟩

private theorem separated (l : List Site) (h : ∀ s ∈ l, Sound s) (hn : ¬ Close l) :
    ∃ x, recover l = some x ∧ Rules l x := by
  induction l with
  | nil => exact ⟨initial,rfl,by simp [initial,Rules,Stable]⟩
  | cons s l ih =>
    have hn' : ¬ Close l := by
      rintro (⟨p,q,a,b,e,ha⟩|⟨p,q,a,b,c,e,ha,hc⟩)
      · exact hn (Or.inl ⟨s::p,q,a,b,by rw [e]; rfl,ha⟩)
      · exact hn (Or.inr ⟨s::p,q,a,b,c,by rw [e]; rfl,ha,hc⟩)
    obtain ⟨x,hx,hr⟩ := ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)) hn'
    rw [recover_cons,hx,Option.bind_some]
    rcases lt_or_ge 0 s.gap with hp|hp
    · exact safe_pos hr hn hp (h _ (by simp))
    · exact safe_nonpos hr hn hp (h _ (by simp))

theorem recover_of_separated {l : List (List ℤ)} (hr : Reduced l)
    (hn : ¬ Close (sites l)) : ∃ x, recover (sites l) = some x := by
  obtain ⟨x,hx,_⟩ := separated _ (sound _ hr) hn
  exact ⟨x,hx⟩

/-- After any four consecutive sites have been excluded, the remaining
sites must contain adjacent nonpositive gaps other than two drops,
a drop next to a gap of one, or two drops separated by a nonsingleton
negative-sign site with gap two. -/
theorem spacing (a b c d : List ℤ) (l : List (List ℤ))
    (hr : Reduced (a::b::c::l ++ [d])) (he : matrixPath (a::b::c::l ++ [d]) = 1) :
    Close (sites (b::c::l)) := by
  by_contra hn
  have hh : Reduced (b::c::l) := by intro w hw; apply hr; simp at hw ⊢; tauto
  obtain ⟨x,hx,_⟩ := separated _ (sound _ hh) hn
  rw [recovery_obstruction a b c d l hr he] at hx
  contradiction

end Burau4.TurnCollection.Interior
