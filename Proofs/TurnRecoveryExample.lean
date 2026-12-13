import Proofs.TurnInterior

/-! A nonperiodic example where two fixed coefficients vanish in
both directions at every cut. Recovery succeeds five times in one
interior. The #guard checks are diagnostics only. -/
namespace Burau4.TurnCollection.Interior

def sample : List (List ℤ) :=
  [[1],[2],[0,2],[1],[3],[0,1],[1],[2],[0,1],
   [1],[2],[0,1],[1],[2],[0,1],[1],[2],[0,1]]

private def fixed (l : List (List ℤ)) : Bool :=
  let u := (count (core l)).1
  u.a == 0 && u.b == 0

#guard Windows.allSplits sample
#guard (List.range sample.length).all fun i =>
  let l := sample.drop i ++ sample.take i
  fixed l && fixed (backwards l)

theorem sample_excluded :
    Reduced sample ∧ admissible sample = true ∧ threeRuns sample = true ∧
    (count (core sample)).1.a = 0 ∧ (count (core sample)).1.b = 0 ∧
    recover (core sample) = some ⟨0,1,1,some 0,true⟩ ∧ matrixPath sample ≠ 1 := by
  have hr : Reduced sample := by simp [Reduced,sample]
  have hx : recover (core sample) = some ⟨0,1,1,some 0,true⟩ := by decide +kernel
  refine ⟨hr,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,hx,?_⟩
  intro he
  have ht := (necessary hr (by decide) he).1
  simp [test,hx] at ht

end Burau4.TurnCollection.Interior

namespace Burau4.TurnCollection.Interior
open Peak
open scoped Fin.NatCast

private instance : NeZero sample.length := ⟨by decide⟩
private def pos (i : Fin 6) : Fin sample.length := ⟨3*i.val+2,by change _ < 18; omega⟩

/-- Each of the six disjoint pairs of comparisons contains a start,
even with arbitrary feasible offsets. -/
theorem sample_starts (a : Fin sample.length → Bool) (ha : feasible sample a = true) :
    6 ≤ (starts a).card := by
  have hp : ∀ i : Fin 6,
      delta sample (pos i) + (info sample (pos i+1)).L ≤ 0 ∧
      (info sample (pos i-1-1+1)).H ≤ delta sample (pos i-1-1) := by decide +kernel
  simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at ha
  let f (i : Fin 6) := if a (pos i - 1) then pos i - 1 else pos i
  have hmem (i : Fin 6) : f i ∈ starts a := by
    obtain ⟨h,k⟩ := hp i
    simp only [starts,Finset.mem_filter,Finset.mem_univ,true_and,f]
    split
    · refine ⟨?_,by assumption⟩
      have hh := ha.1.1 (pos i-1-1)
      by_contra! e
      simp [Peak.lower,Peak.upper,e] at hh k
      omega
    · rename_i hn
      refine ⟨Bool.not_eq_true _ |>.mp hn,?_⟩
      have hh := ha.1.1 (pos i)
      by_contra! e
      simp [Peak.lower,Peak.upper,e] at hh k
      omega
  have hd : ∀ i j : Fin 6, pos i = pos j ∨ pos i = pos j-1 ∨
      pos i-1 = pos j ∨ pos i-1 = pos j-1 → i=j := by decide +kernel
  have hi : Function.Injective f := by
    intro i j h
    apply hd
    unfold f at h
    split_ifs at h <;> tauto
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := starts a)
    f (fun i _ => hmem i) hi.injOn

end Burau4.TurnCollection.Interior

namespace Burau4.TurnCollection.Interior

private def half (n : ℤ) : List (List ℤ) :=
  [[6],[0],[5],[1],[4],[2],[3],[3],[2],[4],[1],[5],[0],[6,n,3,-1]]

/-- Long strings of drops separated by singleton sites of gap two. -/
def alternating := half 11 ++ half 12

#guard Windows.allSplits alternating
#guard (List.range alternating.length).all fun i =>
  let l := alternating.drop i ++ alternating.take i
  fixed l && fixed (backwards l) && !test l && !test (backwards l)

theorem alternating_excluded :
    Reduced alternating ∧ admissible alternating = true ∧ threeRuns alternating = true ∧
    (count (core alternating)).1.a = 0 ∧ (count (core alternating)).1.b = 0 ∧
    recover (core alternating) = some ⟨-1,1,1,none,false⟩ ∧ matrixPath alternating ≠ 1 := by
  have hr : Reduced alternating := by simp [Reduced,alternating,half]
  have hx : recover (core alternating) = some ⟨-1,1,1,none,false⟩ := by decide +kernel
  refine ⟨hr,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,hx,?_⟩
  intro he
  have ht := (necessary hr (by decide) he).1
  simp [test,hx] at ht

end Burau4.TurnCollection.Interior
