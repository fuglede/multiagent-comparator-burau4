import Proofs.FoldSolvable
import Proofs.QuaternionCriterion

/-! A shortest kernel word cannot imply a shorter nontrivial word,
even using injectivity of unbalanced equations and the commutator test.
The rules themselves involve only free words and a finite quotient. -/
namespace Burau4.FoldRigidity
open NormalizedReflectionFrame QuaternionCover Nielsen
open scoped commutatorElement

inductive Follows (w : F) : F → Prop
  | start : Follows w w
  | mul {x y : F} : Follows w x → Follows w y → Follows w (x*y)
  | inv {x : F} : Follows w x → Follows w x⁻¹
  | conj {x : F} (p : F) : Follows w x → Follows w (p*x*p⁻¹)
  | nielsen {x : F} (l : List Move) : Follows w x → Follows w (reword l x)
  | cancel {x y : F} (e : Expression) : e.weight ≠ 0 →
      Follows w (e.fill x * (e.fill y)⁻¹) → Follows w (x*y⁻¹)
  | engel {x : F} (y : cover) : Follows w ⁅x,⁅x,(y : F)⁆⁆ → Follows w ⁅x,(y : F)⁆
  | derived {x y : F} :
      Follows w ⁅⁅x^4,y^4⁆,⁅⁅x^4,y^4⁆,x^4⁆⁆ → Follows w ⁅x,y⁆

variable {w v : F}

theorem Follows.sound (h : Follows w v) (hw : rho (foldFree w) = 1) :
    rho (foldFree v) = 1 := by
  induction h with
  | start => exact hw
  | mul _ _ hx hy => simp [hx,hy]
  | inv _ hx => simp [hx]
  | conj _ _ hx => simp [hx]
  | nielsen l _ hx => exact (reword_ker l _).mpr hx
  | cancel e hn _ hx =>
    simp only [map_mul,map_inv,mul_inv_eq_one] at hx ⊢
    exact e.injective hn hx
  | engel y _ hx => exact QuaternionCover.engel y hx
  | @derived x y _ hx =>
    simp only [map_commutatorElement,map_pow,commutatorElement_eq_one_iff_commute] at hx ⊢
    exact (commute_deep_iff (X := rho (foldFree x)) (Y := rho (foldFree y))
      ⟨x,rfl⟩ ⟨y,rfl⟩).mp hx

theorem Follows.extract {l : List (F × ℤ)} (h : Follows w (l.map fun p => p.1*v^p.2*p.1⁻¹).prod)
    (hn : (l.map Prod.snd).sum ≠ 0) : Follows w v := by
  have hh : Follows w (v*(1 : F)⁻¹) := by
    apply Follows.cancel (Expression.conjugates l) (by rwa [Expression.weight_conjugates])
    simpa [Expression.fill_conjugates] using h
  simpa using hh

def Candidate (w : F) : Prop :=
  w ≠ 1 ∧ ∀ v, Follows w v → v ≠ 1 → w.toWord.length ≤ v.toWord.length ∧ Refined v

theorem shortest_candidate (hn : w ≠ 1) (hw : rho (foldFree w) = 1) :
    ∃ v, Candidate v ∧ rho (foldFree v) = 1 ∧ v.toWord.length ≤ w.toWord.length := by
  classical
  let P (n : ℕ) := ∃ x : F, x ≠ 1 ∧ rho (foldFree x) = 1 ∧ x.toWord.length = n
  have hex : ∃ n, P n := ⟨_,w,hn,hw,rfl⟩
  obtain ⟨x,hx,hk,hl⟩ := Nat.find_spec hex
  refine ⟨x,⟨hx,?_⟩,hk,hl.le.trans (Nat.find_min' hex ⟨w,hn,hw,rfl⟩)⟩
  intro y hy hn
  have he := hy.sound hk
  exact ⟨hl.le.trans (Nat.find_min' hex ⟨y,hn,he,rfl⟩),
    refine_eligible (ThreeCover.eligible_reword hn he []) he⟩

theorem faithful_iff_candidates :
    Faithful ↔ ∀ w : F, Candidate w → rho (foldFree w) ≠ 1 := by
  constructor
  · intro hf x h he
    exact h.1 (faithful_iff_free.mp hf (show (rho.comp foldFree) x = (rho.comp foldFree) 1
      from he.trans (map_one _).symm))
  · intro h
    apply faithful_iff_free.mpr
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hw
    change w = 1
    by_contra hn
    obtain ⟨x,hx,he,_⟩ := shortest_candidate hn hw
    exact h x hx he

end Burau4.FoldRigidity
