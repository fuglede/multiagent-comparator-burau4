import Proofs.CompassOffsetsExtend

/-! Arbitrarily many successive unit jumps with equal signs, and arbitrarily many straight jumps of size two. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {v w : List (ℤ × ℤ)} {i j k l : ℤ} {s : EndsAt}

def rising (b q : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => []
  | n+1 => (n,b+n*q)::rising b q n

theorem rising_profile (b q : ℤ) (lo : 2≤b) (step : b+3≤q) (n : ℕ) :
    ∃ s, scan n (b+n*q) (rising b q n)=some s ∧
      s.bottom.fall=b+n*q ∧ (s.bottom.rise=b+1 ∨ s.bottom.rise=q-b) := by
  induction n with
  | zero =>
    have t : passes [(0,b)] := first_iff.mpr (by rw [abs_of_pos (by omega : 0<b)]; omega)
    simp only [Nat.cast_zero,zero_mul,add_zero,rising]
    obtain ⟨s,h⟩ := Option.isSome_iff_exists.mp t
    refine ⟨s,h,?_⟩
    rw [scan,accept_iff] at h
    obtain ⟨_,_,rfl⟩ := h
    simp [beginAt,seed,grow,abs_of_pos (by omega : 0<b)]
  | succ n ih =>
    obtain ⟨s,h,f,r⟩ := ih
    have u : 0≤(n:ℤ)*q := mul_nonneg (by omega) (by omega)
    have p : 0 < b+n*q := by omega
    have m : 0 < b+(n+1)*q := by rw [add_mul]; omega
    have d : Crest.flip (b+n*q) (b+(n+1)*q)=false := by
      simp [Crest.flip,not_lt.mpr p.le,not_lt.mpr m.le]
    have z : power (b+(n+1)*q) (n+1-n)=1 := by
      simp [power,not_lt.mpr m.le]
    have a : passes ((n+1,b+(n+1)*q)::(n,b+n*q)::rising b q n) := by
      rw [more_iff h (by omega),d,z,abs_of_pos m]
      simp only [required,threshold,abs_one,ite_true,show ¬(1:ℤ)<0 by decide,
        ite_false,Bool.false_eq_true]
      rw [add_mul]
      omega
    obtain ⟨s',e⟩ := Option.isSome_iff_exists.mp a
    rw [rising,Nat.cast_succ]
    refine ⟨s',e,?_⟩
    obtain ⟨v,t,_,_,_,rfl⟩ := cons_iff.mp e
    rw [h] at t
    obtain rfl := Option.some.inj t
    rw [d,z]
    simp [advance,grow,shift,downOne,abs_of_pos m]
    rw [add_mul]
    omega

theorem rising_passes (b q : ℤ) (lo : 2≤b) (step : b+3≤q) (n : ℕ) :
    passes (rising b q n) := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨s,h,_⟩ := rising_profile b q lo step n
    exact Option.isSome_iff_exists.mpr ⟨s,h⟩



def link (x y : ℤ × ℤ) : Prop :=
  3≤|x.2| ∧ x.1≠y.1 ∧ (|x.1-y.1|=1 → Crest.flip y.2 x.2=true) ∧
    (|x.1-y.1|=2 → Crest.flip y.2 x.2=false)

theorem prepend (h : passes ((j,l)::w)) (t : link (i,k) (j,l)) :
    passes ((i,k)::(j,l)::w) := by
  obtain ⟨s,t'⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨u,b,r,e⟩ := t
  change (3:ℤ) ≤ |k| at u
  rw [more_iff t' b,required,abs_power,threshold]
  by_cases a : |i-j|=1
  · rw [ite_eq_left a,ite_eq_left (r a)]
    omega
  rw [ite_eq_right a,ite_eq_right (by rintro ⟨z,l⟩; rw [e z] at l; cases l)]
  exact u

theorem chain (t : w.IsChain link) (h : ∀ a ∈ w, 2≤|a.2|) : passes w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i,k⟩ := p
    cases w with
    | nil => exact first_iff.mpr (h (i,k) (by simp))
    | cons q w =>
      obtain ⟨j,l⟩ := q
      rw [List.isChain_cons_cons] at t
      exact prepend (ih t.2 (fun a z => h a (List.mem_cons_of_mem _ z))) t.1

theorem straight (m : ℤ) (u : 3≤m) (l : List ℤ) (t : l.IsChain (fun i j => 2≤|i-j|)) :
    passes (l.map (fun i => (i,m))) := by
  apply chain
  · induction l with
    | nil => exact List.isChain_nil
    | cons i l ih =>
      cases l with
      | nil => exact List.isChain_singleton _
      | cons j l =>
        rw [List.isChain_cons_cons] at t
        apply List.IsChain.cons_cons _ (ih t.2)
        simp [link,Crest.flip,abs_of_pos (by omega : 0 < m),u]
        have := t.1
        rw [abs_eq_max_neg] at this
        rw [abs_eq_max_neg]
        omega
  intro a h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  dsimp; rw [abs_eq_max_neg]; omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
