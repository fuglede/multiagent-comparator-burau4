import Proofs.TurnRecurrence

/-! A cancellation in the first coefficient requires a consecutive
alternating sum of gaps to vanish with negative sign product. -/
namespace Burau4.TurnCollection.Interior

def gain : List Site → ℤ
  | [] => 0
  | s::l => -s.gap - gain l

def polarity (l : List Site) := (l.map Site.sign).prod

/-- Every nonempty suffix has positive alternating gain. -/
def Rising : List Site → Prop
  | [] => True
  | s::l => 0 < gain (s::l) ∧ Rising l

theorem Rising.nonneg {l : List Site} (h : Rising l) : 0 ≤ gain l := by
  cases l with
  | nil => exact le_rfl
  | cons s l => exact (show 0 < gain (s::l) ∧ Rising l from h).1.le

theorem Rising.negative {l : List Site} (h : Rising l) : ∀ s ∈ l, s.gap < 0 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [Rising,gain] at h
    have := h.2.nonneg
    intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · omega
    · exact ih h.2 _ hs

/-- A single zero gap of negative sign, or a block of strictly
negative gaps with exact alternating balance and odd sign parity. -/
def Resonant (l : List Site) : Prop :=
  ∃ (before after w : List Site) (s : Site),
    l = before ++ (s::w) ++ after ∧ Rising w ∧ gain (s::w) = 0 ∧ polarity (s::w) = -1

private theorem next_high (s : Site) (u v : Window) (h : u.n < -s.gap+v.n) :
    (next s u v).n = -s.gap+v.n ∧ (next s u v).a = s.sign*v.a := by
  simp [next,shift,Window.add,Window.read,max_eq_left h.le,h.ne',show -s.gap+v.n ≠ u.n-1 by omega]

private theorem next_low (s : Site) (u v : Window) (h : -s.gap+v.n < u.n) :
    (next s u v).n = u.n ∧ (next s u v).a = u.a := by
  simp [next,shift,Window.add,Window.read,max_eq_right h.le,h.ne',show u.n ≠ -s.gap+v.n-1 by omega]

private theorem next_tie (s : Site) (u v : Window) (h : -s.gap+v.n = u.n) :
    (next s u v).n = u.n ∧ (next s u v).a = s.sign*v.a + u.a := by
  simp [next,shift,Window.add,Window.read,h]

private theorem pol_sq (w : List Site) (h : ∀ s ∈ w, s.sign*s.sign = 1) :
    polarity w * polarity w = 1 := by
  induction w with
  | nil => rfl
  | cons s l ih =>
    rw [show polarity (s::l) = s.sign * polarity l from rfl, mul_mul_mul_comm,
        h s (by simp),ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)),one_mul]

private theorem no_cancel (l : List Site) (hu : ∀ s ∈ l, s.sign*s.sign = 1)
    (hn : ¬ Resonant l) :
    ∃ w t, l = w ++ t ∧ Rising w ∧
      (count l).1.n - (count l).2.n = gain w ∧
      0 < polarity w * (count l).1.a * (count l).2.a := by
  induction l with
  | nil => exact ⟨[],[],rfl,trivial,rfl,by decide⟩
  | cons s l ih =>
    have hh := hu s (by simp)
    have hnr : ¬ Resonant l := by
      rintro ⟨p,q,w,b,e,h,g,k⟩
      exact hn ⟨s::p,q,w,b,by rw [e]; rfl,h,g,k⟩
    obtain ⟨w,t,he,hr,hg,hc⟩ := ih (fun x hx => hu x (by simp [hx])) hnr
    let u := (count l).1
    let v := (count l).2
    change u.n - v.n = gain w at hg
    change 0 < polarity w * u.a * v.a at hc
    have hsq : polarity w * polarity w = 1 := by
      apply pol_sq
      intro x hx
      exact hu x (by simp [he,hx])
    have hnz : u.a ≠ 0 := by intro h; simp [h] at hc
    have pos : 0 < u.a * u.a := mul_self_pos.mpr hnz
    change ∃ p t, s::l = p ++ t ∧ Rising p ∧ (next s u v).n - u.n = gain p ∧
      0 < polarity p * (next s u v).a * u.a
    rcases lt_trichotomy u.n (-s.gap+v.n) with h|h|h
    · obtain ⟨heq,ha⟩ := next_high s u v h
      refine ⟨s::w,t,by rw [he]; rfl,?_,?_,?_⟩
      · rw [Rising,gain]
        exact ⟨by omega,hr⟩
      · rw [heq,gain]; omega
      · rw [ha,show polarity (s::w) = s.sign * polarity w from rfl,
          show s.sign*polarity w*(s.sign*v.a)*u.a =
            s.sign*s.sign*(polarity w*u.a*v.a) by ring,hh,one_mul]
        exact hc
    · obtain ⟨heq,ha⟩ := next_tie s u v h.symm
      have hs : s.sign * polarity w ≠ -1 := by
        intro hs
        exact hn ⟨[],t,w,s,by rw [he]; rfl,hr,by rw [gain]; omega,hs⟩
      have hs' : s.sign = polarity w := by
        have h₁ := (sq_eq_one_iff.mp (show s.sign^2 = 1 by rw [sq,hh]))
        have h₂ := (sq_eq_one_iff.mp (show polarity w ^2 = 1 by rw [sq,hsq]))
        rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> simp [h₁,h₂] at hs ⊢
      refine ⟨[],s::l,rfl,trivial,by rw [gain,heq,sub_self],?_⟩
      rw [ha,hs',show polarity [] = 1 from rfl,one_mul,add_mul,mul_right_comm]
      exact add_pos hc pos
    · obtain ⟨heq,ha⟩ := next_low s u v h
      refine ⟨[],s::l,rfl,trivial,by rw [gain,heq,sub_self],?_⟩
      rw [ha,show polarity [] = 1 from rfl,one_mul]
      exact pos

theorem valid_sites (l : List (List ℤ)) : ∀ s ∈ sites l, s.sign*s.sign = 1 := by
  induction l with
  | nil => simp [sites]
  | cons a l ih =>
    match l with
    | [] | [_] => simp [sites]
    | b::c::l =>
      rw [sites]
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · exact sgn_sq b
      · exact ih _ hs

theorem resonant_of_zero (l : List (List ℤ)) (h : (count (sites l)).1.a = 0) :
    Resonant (sites l) := by
  by_contra hn
  obtain ⟨_,_,_,_,_,hc⟩ := no_cancel _ (valid_sites l) hn
  simp [h] at hc

/-- All gaps of a longer resonance are strictly negative. -/
theorem Resonant.shape {l : List Site} (h : Resonant l) :
    (∃ s ∈ l, s.gap = 0 ∧ s.sign = -1) ∨
    ∃ (p q : List Site) (s t : Site) (w : List Site),
      l = p ++ (s::t::w) ++ q ∧ (∀ b ∈ s::t::w, b.gap < 0) ∧
      gain (s::t::w) = 0 ∧ polarity (s::t::w) = -1 := by
  obtain ⟨p,q,w,s,rfl,hr,hg,hp⟩ := h
  cases w with
  | nil =>
    left
    simp [gain] at hg
    exact ⟨s,by simp,hg,by simpa [polarity] using hp⟩
  | cons t w =>
    right
    refine ⟨p,q,s,t,w,rfl,?_,hg,hp⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · have hpos : 0 < gain (t::w) := (show 0 < gain (t::w) ∧ Rising w from hr).1
      rw [gain] at hg
      omega
    · exact hr.negative _ hb

/-- With the two outer turns removed, every site except the two
endpoints is available. The interior sites must contain a resonance. -/
theorem resonance (a b c d : List ℤ) (l : List (List ℤ))
    (hr : Reduced (a::b::c::l ++ [d])) (he : matrixPath (a::b::c::l ++ [d]) = 1) :
    Resonant (sites (b::c::l)) :=
  resonant_of_zero _ (closure a b c d l hr he).1

private theorem negative_sign (l : List Site) (h : polarity l = -1) :
    ∃ s ∈ l, s.sign < 0 := by
  by_contra! hn
  have hh : 0 ≤ polarity l := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact hn s hs
  omega

theorem Resonant.witness {l : List Site} (h : Resonant l) :
    ∃ s ∈ l, s.gap ≤ 0 ∧ s.sign < 0 := by
  rcases h.shape with ⟨s,hs,hg,hp⟩ | ⟨p,q,s,t,w,rfl,hg,_,hp⟩
  · exact ⟨s,hs,hg.le,by omega⟩
  · obtain ⟨b,hb,h⟩ := negative_sign _ hp
    exact ⟨b,List.mem_append_left _ (List.mem_append_right _ hb),(hg _ hb).le,h⟩

end Burau4.TurnCollection.Interior
