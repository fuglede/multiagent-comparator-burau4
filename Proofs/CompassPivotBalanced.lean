import Proofs.CompassPivotIdentity

/-! A test with exactly n letters of each kind. It suffices to check a single corner on deleting any final Q. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


variable {w v s : List Bool}

theorem IdentityCycle.cut (h : IdentityCycle (s++[false])) : cutTest true s := by
  have hn := h.equal
  simp at hn
  have ht : near (wrap true s) := by simp [near,wrap,hn]
  apply cut_test ht
  apply exchange_iff_seam.mpr
  refine ⟨(s++[false]).count false,?_⟩
  rw [merge_iff]
  exact h.eq

theorem IdentityCycle.last (h : IdentityCycle w) :
    ∃ s, w ~r (s++[false]) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp h.positive)
  exact ⟨b++a,by
    have hh := List.isRotated_append (l := a++[false]) (l' := b)
    simpa using hh⟩

theorem IdentityCycle.minimum (h : IdentityCycle w) : 21 ≤ w.count false := by
  obtain ⟨s,hs⟩ := h.last
  have ht := (h.turn hs).cut.2.1
  rw [hs.perm.count_eq]
  simp [wrap] at ht ⊢
  omega

structure ShortIdentity (w : List Bool) : Prop extends IdentityCycle w where
  shortest : ∀ v, IdentityCycle v → w.length ≤ v.length

theorem short_identity (hf : ¬ Faithful) : ∃ w, ShortIdentity w := by
  obtain ⟨w,hw⟩ := identity_of_failure hf
  have he : ∃ n, ∃ v, IdentityCycle v ∧ v.length = n := ⟨_,w,hw,rfl⟩
  classical
  obtain ⟨v,hv,hn⟩ := Nat.find_spec he
  exact ⟨v,hv,fun t ht => hn.le.trans (Nat.find_min' he ⟨_,ht,rfl⟩)⟩

theorem ShortIdentity.local_le (h : ShortIdentity w) (a : Bool) :
    (legs a w).count .long ≤ (legs a w).count .short := by
  have he := (cycle_parse h.toIdentityCycle.closed a).1
  have ht : IdentityCycle (read a (legs a w)) := he.symm ▸ h.toIdentityCycle
  have hl := length_change a (legs a w)
  rw [he] at hl
  have := h.shortest _ ht.pivot
  omega

theorem ShortIdentity.turn (h : ShortIdentity w) (hr : w ~r v) : ShortIdentity v :=
  ⟨h.toIdentityCycle.turn hr,fun _ hz => hr.perm.length_eq.ge.trans (h.shortest _ hz)⟩

def suite (v : List Bool) :=
  21 ≤ v.count false ∧ v.count true = v.count false ∧
  (∀ s, v = s++[false] → cutTest true s)

def survives (w : List Bool) (inspect : Set (List Bool)) :=
  ∀ v ∈ inspect, Route true w v → w.length ≤ v.length ∧ suite v ∧
    (v.length = w.length → ∀ a, (legs a v).count .long ≤ (legs a v).count .short)

theorem ShortIdentity.survives (h : ShortIdentity w) (inspect : Set (List Bool)) : Pivot.survives w inspect := by
  intro v _ hv
  have hi := h.toIdentityCycle.along hv
  refine ⟨h.shortest _ hi,⟨hi.minimum,hi.equal,?_⟩,?_⟩
  · rintro s rfl
    exact hi.cut
  · intro hl
    have hm : ShortIdentity v := ⟨hi,fun y hy => hl.le.trans (h.shortest y hy)⟩
    exact hm.local_le



theorem ShortIdentity.flip (h : ShortIdentity w) : ShortIdentity (Compass.flip w) :=
  ⟨h.toIdentityCycle.flipDir,fun t ht => by simpa [Compass.flip] using h.shortest t ht⟩

def cyclicTests (w : List Bool) :=
  ∀ r, w ~r r →
    (∀ a, (legs a r).count .long ≤ (legs a r).count .short) ∧
    ∀ s, r = s++[false] → cutTest true s

theorem ShortIdentity.cyclicTests (h : ShortIdentity w) : Pivot.cyclicTests w := by
  intro r hr
  have hh := h.turn hr
  refine ⟨hh.local_le,?_⟩
  rintro s rfl
  exact hh.toIdentityCycle.cut

def family (n : ℕ) : Set (List Bool) :=
  {s | s.count true = n ∧ s.count false + 1 = n ∧
      cyclicTests (s++[false]) ∧ cyclicTests (flip (s++[false]))}

theorem family_finite (n : ℕ) : (family n).Finite := by
  apply finite_by_length (2*n-1)
  intro s h
  have := h.1
  have := h.2.1
  have := counts s
  omega

theorem failure_balanced (hf : ¬ Faithful) :
    ∃ n, 21 ≤ n ∧ ∃ s ∈ family n, ShortIdentity (s++[false]) := by
  obtain ⟨w,hw⟩ := short_identity hf
  obtain ⟨s,hs⟩ := hw.toIdentityCycle.last
  have hh := hw.turn hs
  have he := hh.equal
  simp at he
  refine ⟨_,hh.toIdentityCycle.minimum,s,⟨?_,?_,hh.cyclicTests,hh.flip.cyclicTests⟩,hh⟩
  · simpa using he
  · simp

theorem faithful_iff_balanced :
    Faithful ↔ ∀ n, 21 ≤ n → ∀ s ∈ family n, pencil s 0 0 ≠ 0 := by
  refine ⟨fun hf _ _ _ _ => corner_ne hf _,fun h => ?_⟩
  by_contra hf
  obtain ⟨n,hn,s,hs,hh⟩ := failure_balanced hf
  exact h n hn s hs (corner_zero_of_scalar hh.eq)

theorem faithful_iff_pivots (inspect : List Bool → Set (List Bool)) :
    Faithful ↔ ∀ n, 21 ≤ n → ∀ s ∈ family n, survives (s++[false]) (inspect s) →
      trace (pencil (wrap true s)) ≠ X^(n+1) := by
  refine ⟨fun hf n _ s hs _ => ?_,fun h => ?_⟩
  · have hn := hs.2.1
    have hc := (hs.2.2.1 _ (.refl _)).2 s rfl
    have ht : (wrap true s).count false + 2 = n+1 := by simp [wrap]; omega
    rw [← ht]
    exact near_trace_ne hf hc.1
  · by_contra hf
    obtain ⟨n,hn,s,hs,hh⟩ := failure_balanced hf
    have he : pencil (wrap true s) = Match.lift ((s++[false]).count false) seam :=
      (merge_iff s true _).mpr hh.eq
    have ht : (s++[false]).count false = n := by simpa using hs.2.1
    apply h n hn s hs (hh.survives _)
    rw [he,ht,Match.lift,trace_smul,smul_eq_mul,pow_succ]
    simp [seam,Matrix.trace,Fin.sum_univ_three]
end
end Burau4.Compass.Pivot
