import Proofs.TurnSpacing
import Proofs.TurnResonance
import Proofs.TurnOffsets

/-! Interior tests at every cyclic cut and in both directions. -/
namespace Burau4.TurnCollection.Interior
open TurnDegrees NormalizedReflectionFrame

def backwards (l : List (List ℤ)) := l.reverse.map List.reverse

theorem backwards_reduced {l : List (List ℤ)} (hr : Reduced l) : Reduced (backwards l) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hne,hc⟩ := hr _ (List.mem_reverse.mp hv)
  exact ⟨by simpa using hne, List.isChain_reverse.mpr (hc.imp fun _ _ h => Ne.symm h)⟩

theorem reverse_atoms (w : List ℤ) :
    (w.reverse.map atom).prod = (w.map atom).prod⁻¹ := by
  induction w with
  | nil => simp
  | cons i l ih =>
    simp only [List.reverse_cons,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,mul_inv_rev,atom_inv,ih]

theorem backwards_path (l : List (List ℤ)) :
    matrixPath (backwards l) = swap * (matrixPath l)⁻¹ * swap := by
  induction l with
  | nil => simp [matrixPath,backwards,swap_square]
  | cons w l ih =>
    simp only [backwards,matrixPath,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one] at ih ⊢
    rw [ih,reverse_atoms,mul_inv_rev,mul_inv_rev,TurnDegrees.swap_inv]
    simp only [mul_assoc]

def core (l : List (List ℤ)) := sites l.dropLast.tail

def test (l : List (List ℤ)) : Bool :=
  let s := core l
  let u := (count s).1
  decide (u.a = 0) && decide (u.b = 0) && (recover s).isNone

def allCuts (l : List (List ℤ)) : Bool :=
  (List.range (l.length+1)).all fun i =>
    let r := l.drop i ++ l.take i
    test r && test (backwards r)

def Necessary (l : List (List ℤ)) : Prop :=
  test l = true ∧ Resonant (core l) ∧ Close (core l)

theorem necessary {l : List (List ℤ)} (hr : Reduced l) (hl : 4 ≤ l.length)
    (he : matrixPath l = 1) : Necessary l := by
  cases l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton l d =>
    match l with
    | [] | [_] | [_,_] => simp at hl
    | a::b::c::l =>
      obtain ⟨h₁,h₂⟩ := closure a b c d l hr he
      simp only [Necessary,test,core,List.dropLast_concat,List.tail_cons,h₁,h₂,
        recovery_obstruction a b c d l hr he]
      exact ⟨rfl,resonance a b c d l hr he,spacing a b c d l hr he⟩

theorem both {p q : List (List ℤ)} (hr : Reduced (p++q)) (hl : 4 ≤ (p++q).length)
    (he : matrixPath (p++q) = 1) : Necessary (q++p) ∧ Necessary (backwards (q++p)) := by
  have hr' : Reduced (q++p) := fun w hw => hr _ (by simpa [or_comm] using hw)
  have he' : matrixPath (q++p) = 1 := by
    simp only [matrixPath,List.map_append,List.prod_append] at he ⊢
    exact mul_eq_one_comm.mp he
  refine ⟨necessary hr' (by simpa [Nat.add_comm] using hl) he',
    necessary (backwards_reduced hr') (by simpa [backwards,Nat.add_comm] using hl) ?_⟩
  rw [backwards_path,he',inv_one,mul_one,swap_square]

theorem allCuts_of_identity {l : List (List ℤ)} (hr : Reduced l) (hl : 4 ≤ l.length)
    (he : matrixPath l = 1) : allCuts l = true := by
  apply List.all_eq_true.mpr
  intro i _
  have h := both (p := l.take i) (q := l.drop i) (by rwa [List.take_append_drop])
    (by rwa [List.take_append_drop]) (by rwa [List.take_append_drop])
  simp only [h.1.1,h.2.1,Bool.and_self]

end Burau4.TurnCollection.Interior

namespace Burau4.TurnCollection

theorem faithful_iff_interior :
    Faithful ↔ ∀ (l : List (List ℤ)) [NeZero l.length], Reduced l →
      admissible l = true → Windows.allSplits l = true → threeRuns l = true →
      (∀ a, Peak.feasible l a = true → 2 < (Peak.starts a).card) →
      Interior.allCuts l = true → matrixPath l ≠ 1 := by
  rw [faithful_iff_feasible_runs]
  refine ⟨fun h l _ hr ha hw ht hp _ => h l hr ha hw ht hp,?_⟩
  intro h l _ hr ha hw ht hp he
  apply h l hr ha hw ht hp _ he
  apply Interior.allCuts_of_identity hr _ he
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ha
  omega

end Burau4.TurnCollection
