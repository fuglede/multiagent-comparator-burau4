import Proofs.CompassPivotCriteria

/-! Use arbitrary chains of pivot changes, flips and (in the closed case) cyclic permutations. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section


inductive Route (closed : Bool) : List Bool → List Bool → Prop
  | start (w) : Route closed w w
  | turn {w u v} : Route closed w u → closed = true → u ~r v → Route closed w v
  | flipDir {w u} : Route closed w u → Route closed w (flip u)
  | pivot {w a l} : Route closed w (read a l) → Route closed w (change a l)

variable {w v : List Bool}

theorem Route.open_path (h : Route false w v) (hw : pencil w 0 0 = 0) : pencil v 0 0 = 0 := by
  induction h with
  | start => exact hw
  | turn _ he => contradiction
  | flipDir _ ih => exact (flip_corner _).mpr ih
  | pivot _ ih => exact (changed _ _).corner_iff.mp ih

theorem Route.closed_path (h : Route true w v) (hw : Square w) (ho : w.length % 2 = 1) :
    Square v ∧ v.length % 2 = 1 := by
  induction h with
  | start => exact ⟨hw,ho⟩
  | turn _ _ hr ih =>
    obtain ⟨hs,he⟩ := ih
    exact ⟨hs.rotate hr,hr.perm.length_eq ▸ he⟩
  | flipDir _ ih =>
    obtain ⟨hs,he⟩ := ih
    exact ⟨hs.flip_dir,by simpa [flip] using he⟩
  | @pivot a l _ ih =>
    obtain ⟨hs,he⟩ := ih
    have hc := (circuit_iff _ _).mpr hs.closed
    have := hc.shift.1
    exact ⟨(hc.square he).mp hs,by omega⟩

def localTest (v : List Bool) :=
  ∀ a, endPad a v = [] → (legs a v).count .long ≤ (legs a v).count .short

def tests (closed : Bool) (w : List Bool) :=
  ∀ v, Route closed w v →
    w.length ≤ v.length ∧ (v.length = w.length → localTest v ∧ Cusp.Tests closed v)

theorem open_tests (hm : ShortestCorner w) (hz : pencil w 0 0 = 0) : tests false w := by
  intro v hv
  have he := hv.open_path hz
  refine ⟨hm _ he,fun hl => ?_⟩
  have hn : ShortestCorner v := by rwa [ShortestCorner,hl]
  refine ⟨?_,Cusp.open_tests (Ray.open_tests hn he) he⟩
  intro a ha
  have hr : read a (legs a v) = v := by rw [read_parse,ha,List.append_nil]
  have hg := hn _ ((changed a (legs a v)).corner_iff.mp (by rwa [hr]))
  have hi := length_change a (legs a v)
  rw [hr] at hi
  omega

theorem closed_tests (hm : Shortest w) (hs : Square w) (ho : w.length % 2 = 1) :
    tests true w := by
  intro v hv
  obtain ⟨ht,he⟩ := hv.closed_path hs ho
  refine ⟨hm _ ht he,fun hl => ?_⟩
  have hn : Shortest v := by rwa [Shortest,hl]
  exact ⟨fun a _ => cycle_test ht he hn a,Cusp.closed_tests (Ray.closed_tests hn ht he) ht he⟩


theorem faithful_iff_closed :
    Faithful ↔ ∀ k, 10 ≤ k → k % 2 = 0 → ∀ w ∈ closedRuns k,
      tests true w → (pencil w).trace ≠ X^high w := by
  refine ⟨fun h k hk he w hw _ => faithful_iff_closedRuns.mp h k hk he w hw,fun ht => ?_⟩
  by_contra hf
  obtain ⟨m,w,hw,hs,hm⟩ := minimal_witness hf
  have hc : Candidate w := hw.1.1.2.2.2.1
  have ho := hc.2.2.1
  have hq : 8 ≤ m := by rw [← hw.1.1.1]; have := hs.eight ho; omega
  exact ht _ (hs.ten_changes ho) (changes_even w) w
    ⟨rfl,hm.by_changes hs ho,⟨m,hq,hw⟩,hs.eight_pairs ho,hs.incidence ho,
      hs.partition ho,fun e => ⟨hs.eight_length ho e,hs.double_q ho e⟩⟩
    (closed_tests hm hs ho) ((trace_iff hs.closed ho).mpr hs.eq)

theorem faithful_iff_open :
    Faithful ↔ ∀ k, 5 ≤ k → ∀ w ∈ openRuns k, tests false w → pencil w 0 0 ≠ 0 := by
  refine ⟨fun h _ _ w _ _ => corner_ne h w,fun ht => ?_⟩
  by_contra hf
  rw [faithful_iff_corner] at hf
  push Not at hf
  obtain ⟨l,hl⟩ := hf
  have he : ∃ n, ∃ t : List Bool, pencil t 0 0 = 0 ∧ t.length = n := ⟨_,l,hl,rfl⟩
  classical
  obtain ⟨v,hv,hn⟩ := Nat.find_spec he
  have hm : ShortestCorner v := by
    intro r hr
    rw [hn]
    exact Nat.find_min' he ⟨r,hr,rfl⟩
  exact ht _ (Nat.succ_le_succ (corner_four_changes hv)) v
    ⟨rfl,hm.by_changes hv,corner_three hv,remaining hv,corner_partition hv⟩ (open_tests hm hv) hv
end
end Burau4.Compass.Pivot
