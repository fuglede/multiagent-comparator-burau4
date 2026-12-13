import Proofs.CompassLeadingAmbiguity

/-! The pair comparison is exact for an additional strict descent at the observed end. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}

theorem shift_exists (b : Bool) (p : Parity.Letter) (k : ℤ) :
    ∃ q : Parity.Letter, q.2=p.2 ∧ Parity.orient b (disp q p)=k := by
  refine ⟨(p.1+power (sign p.2) (Parity.orient b k),p.2),rfl,?_⟩
  simp only [disp,power,Parity.orient]
  split_ifs <;> omega

theorem pair_drop {x : R} (e : stored x (topPair b w)) :
    ∃ k : ℤ, Col.Cap (T k*x+observed b w) (height b w-2) := by
  obtain ⟨i,z,_⟩ := e
  have t := z.shift (height b w-i)
  rw [sub_add_cancel] at t
  have g : Jet (observed b w) (height b w) (topPair b w).1 (topPair b w).2 :=
    ⟨extreme b w,rfl⟩
  have f := t.add g
  rw [neg_add_cancel,neg_add_cancel] at f
  have h : Jet _ (height b w-1) 0 _ := ⟨f.drop,rfl⟩
  exact ⟨_,h.drop.cap.mono (by omega)⟩

theorem repeated_iff (a : succeeds b (p::v)=true) :
    saved b p v=some (topPair b (p::v)) ↔
      ∃ q : Parity.Letter, q.2=p.2 ∧ height b (q::p::v)<height b (p::v) := by
  have t := copy_pair a
  constructor
  · intro e
    rw [e,records] at t
    obtain ⟨k,g⟩ := pair_drop t
    obtain ⟨q,f,h⟩ := shift_exists b p k
    refine ⟨q,f,?_⟩
    rw [drop_iff,straight_input f,h]
    exact g
  rintro ⟨q,f,l⟩
  rw [drop_iff,straight_input f] at l
  exact (t.shift (Parity.orient b (disp q p))).forced (save l)



theorem unique_within_sign (s : p.2=q.2)
    (f : height b (p::w) ≤ height b w) (g : height b (q::w) ≤ height b w) :
    p=q := by
  have t : Parity.opposite p=Parity.opposite q :=
    same_sign_level (v:=p::w) (w:=q::w)
      (by rw [back_height]; exact f) (by rw [back_height]; exact g)
      (by simp [Parity.opposite,s]) (by rw [Descent.back,Descent.back])
  exact Prod.ext (show (Parity.opposite p).1=(Parity.opposite q).1 from congrArg Prod.fst t) s

theorem single_iff (a : succeeds b (p::v)=true) :
    saved b p v≠some (topPair b (p::v)) ↔
      ∀ q, height b (q::p::v)<height b (p::v) → q=Parity.opposite p := by
  rw [Ne,repeated_iff a]
  constructor
  · intro l q h
    refine unique_within_sign ?_ h.le (by rw [back_height]; exact (rises a).le)
    have t : q.2≠p.2 := fun s => l ⟨q,s,h⟩
    cases i : q.2 <;> cases j : p.2 <;> simp [Parity.opposite,i,j] at t ⊢
  rintro h ⟨q,s,l⟩
  rw [h q l] at s
  simp [Parity.opposite] at s
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
