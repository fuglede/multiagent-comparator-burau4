import Proofs.CompassSignalPotential

/-! One direction alone can certify that a reduced signed word survives. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

def Follows (D : ℤ) (b : Bool) : Curve → Walk → Prop
  | _, [] => True
  | t, (i,true)::w =>
      (b = true → i+2*(count w).a = center D t) ∧ Follows D b t.next w
  | t, (i,false)::w =>
      (b = false → -i+2*(count w).a = center D t.prev) ∧ Follows D b t.prev w

def excess (D : ℤ) (t : Curve) (w : Walk) := bill D t w - potential D t (heightSum w)

theorem excess_up (D i : ℤ) (t : Curve) (w : Walk) :
    excess D t ((i,true)::w) =
      excess D t.next w + (rate D t (i+2*(count w).a) - best D t) := by
  rw [excess,excess,heightSum,potential_up,bill_up]; ring

theorem excess_down (D i : ℤ) (t : Curve) (w : Walk) :
    excess D t ((i,false)::w) =
      excess D t.prev w - (rate D t.prev (-i+2*(count w).a) - best D t.prev) := by
  rw [excess,excess,heightSum,potential_down,bill_down]; ring

theorem align {D : ℤ} (hD : 0 < D) (t : Curve) (w : Walk) :
    (Follows D true t w → excess D t w ≤ 0 ∧ (excess D t w = 0 → Follows D false t w)) ∧
    (Follows D false t w → 0 ≤ excess D t w ∧ (excess D t w = 0 → Follows D true t w)) := by
  induction w generalizing t with
  | nil => simp [excess,bill,heightSum,potential_zero,energy,count,start,evaluate,Follows]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · simp only [Follows,excess_down]
      obtain ⟨a,b⟩ := minimum_rate hD t.prev (-i+2*(count w).a)
      constructor
      · rintro ⟨_,h⟩
        obtain ⟨c,d⟩ := (ih t.prev).1 h
        exact ⟨by omega,fun he => ⟨fun _ => b (by omega),d (by omega)⟩⟩
      · rintro ⟨he,h⟩
        obtain ⟨c,d⟩ := (ih t.prev).2 h
        rw [he trivial,best,sub_self,sub_zero]
        exact ⟨c,fun hh => ⟨by simp,d hh⟩⟩
    · simp only [Follows,excess_up]
      obtain ⟨a,b⟩ := minimum_rate hD t (i+2*(count w).a)
      constructor
      · rintro ⟨he,h⟩
        obtain ⟨c,d⟩ := (ih t.next).1 h
        rw [he trivial,best,sub_self,add_zero]
        exact ⟨c,fun hh => ⟨by simp,d hh⟩⟩
      · rintro ⟨_,h⟩
        obtain ⟨c,d⟩ := (ih t.next).2 h
        exact ⟨by omega,fun he => ⟨fun _ => b (by omega),d (by omega)⟩⟩

theorem aligned_sign {D : ℤ} {t : Curve} {i : ℤ} {b : Bool} {w : Walk}
    (hr : FreeGroup.IsReduced ((i,b)::w)) (hu : Follows D true t ((i,b)::w))
    (hd : Follows D false t ((i,b)::w)) :
    if b then 0 < heightSum ((i,b)::w) else heightSum ((i,b)::w) < 0 := by
  induction w generalizing t i b with
  | nil => cases b <;> simp [heightSum]
  | cons p w ih =>
    obtain ⟨j,c⟩ := p
    obtain ⟨h,ht⟩ := FreeGroup.isReduced_cons_cons.mp hr
    change (i = j → b = c) at h
    cases b <;> cases c
    · have he := ih ht hu.2 hd.2
      simp only [heightSum,Bool.false_eq_true,ite_false] at he ⊢
      omega
    · simp [Follows,count,up] at hu hd
      exact False.elim (Bool.false_ne_true (h (by omega)))
    · simp [Follows,count,down] at hu hd
      exact False.elim (Bool.false_ne_true.symm (h (by omega)))
    · have he := ih ht hu.2 hd.2
      simp only [heightSum,ite_true] at he ⊢
      omega


theorem excess_zero {w : Walk} (h : run w = 1) (D : ℤ) (t : Curve) : excess D t w = 0 := by
  obtain ⟨hl,hc⟩ := closed h
  simp [excess,bill,hl,potential_zero,zero_energy h,hc,evaluate,start]

theorem survives {D : ℤ} {t : Curve} {w : Walk} {b : Bool}
    (hn : w ≠ []) (hr : FreeGroup.IsReduced w) (hD : 0 < D)
    (hf : Follows D b t w) : run w ≠ 1 := by
  intro h
  have he := excess_zero h D t
  have hb : Follows D true t w ∧ Follows D false t w := by
    cases b
    · exact ⟨((align hD t w).2 hf).2 he,hf⟩
    · exact ⟨hf,((align hD t w).1 hf).2 he⟩
  obtain ⟨⟨i,c⟩,l,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hl := aligned_sign hr hb.1 hb.2
  rw [(closed h).1] at hl
  split at hl <;> omega
end
end Burau4.Compass.Signal
