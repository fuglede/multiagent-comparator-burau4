import Proofs.CompassLeadingRead

/-! A one-ended scan on six integers, with a precise characterization of success. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

def scanTwo (b : Bool) : Parity.Letter → Walk → Option Track
  | _, [] => some (first b)
  | p, q::v =>
    match scanTwo b q v with
    | none => none
    | some t =>
      let r := t.next b p q
      if r.c.a=0 ∨ r.repeats=true then none else some r

def passes (b : Bool) : Walk → Bool
  | [] => true
  | p::v => (scanTwo b p v).isSome

variable {b : Bool} {v w : Walk} {p q : Parity.Letter} {t : Track}

theorem extend_rise (s : succeeds b v=true) (l : height b v<height b (p::v)) :
    succeeds b (p::v)=true := by
  apply succeeds_iff.mpr
  rintro (_|⟨r,u⟩) i w e
  · cases e
    rw [show (observed b v).degree=_ from measured _ _,
      show (observed b (p::v)).degree=_ from measured _ _,WithBot.coe_lt_coe]
    exact l
  exact climbs s u i w (List.cons.inj e).2

theorem extend_distinct (s : distinct b v) (l : succeeds b (p::v)=true)
    (n : saved b p v≠some (topPair b (p::v))) : distinct b (p::v) := by
  refine ⟨l,?_⟩
  rintro (_|⟨r,u⟩) i w e
  · cases e; exact n
  exact s.2 u i w (List.cons.inj e).2

theorem scan_sound (a : scanTwo b p v=some t) :
    accurate b p v t ∧ distinct b (p::v) := by
  induction v generalizing p t with
  | nil =>
    simp [scanTwo] at a
    subst t
    refine ⟨by rw [accurate,point_start]; exact first_valid b,extend_distinct ?_ ?_ ?_⟩
    · exact ⟨rfl,fun _ _ _ e => by simp at e⟩
    · rfl
    simp [saved]
  | cons q v ih =>
    cases h : scanTwo b q v with
    | none => simp [scanTwo,h] at a
    | some u =>
      obtain ⟨f,g⟩ := ih h
      rw [scanTwo,h] at a
      simp only at a
      split at a
      · contradiction
      next l =>
        obtain rfl := Option.some.inj a
        have n := (not_or.mp l).1
        have x := (f.moves p).2 n
        have y := extend_rise g.1 ((f.moves p).1.mp n)
        exact ⟨x,extend_distinct g y (fun e => (not_or.mp l).2 ((x.repeated y).mpr e))⟩



theorem scan_complete (a : distinct b (p::v)) : ∃ t, scanTwo b p v=some t := by
  induction v generalizing p with
  | nil => exact ⟨_,rfl⟩
  | cons q v ih =>
    obtain ⟨t,h⟩ := ih a.tail
    have f := (scan_sound h).1
    have n := (f.moves p).1.mpr (rises a.1)
    have z := (f.moves p).2 n
    have g : (t.next b p q).repeats≠true := fun e => a.2 [] p _ rfl ((z.repeated a.1).mp e)
    exact ⟨t.next b p q,by simp [scanTwo,h,n,g]⟩

theorem passes_iff : passes b w=true ↔ distinct b w := by
  cases w with
  | nil => exact iff_of_true rfl ⟨rfl,fun _ _ _ e => by simp at e⟩
  | cons p v =>
    rw [passes,Option.isSome_iff_exists]
    exact ⟨fun ⟨_,h⟩ => (scan_sound h).2,scan_complete⟩

theorem scan_unique (a : passes b v=true) (c : succeeds b w=true)
    (e : output (Y v)=output (Y w)) : v=w := (passes_iff.mp a).unique c e
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
