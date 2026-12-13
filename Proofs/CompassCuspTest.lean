import Proofs.CompassCuspDegree

/-! A nonempty reduced list bounds the number of zeros of any entry. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd word)

def test (l : List Cmd) := family (spec (pencil (word 0 l))) (cancel (axes l))

theorem test_eval (l : List Cmd) (k : ℕ) (i j : Fin 3) :
    eval (k : E) (test l i j) = ev (pencil (word k l) i j) := by
  change (evalRingHom (k : E)).mapMatrix (test l) i j = spec (pencil (word k l)) i j
  rw [test,family_eval,cancel_prod,evaluate k]

theorem test_degree {l : List Cmd} (h : ¬ flat l) (i j : Fin 3) :
    test l i j ≠ 0 ∧ (test l i j).natDegree = (cancel (axes l)).length :=
  exact_degree (cancel_reduced _) h _ i j

theorem fixed_of_flat {l : List Cmd} (h : flat l) (k : ℕ) :
    spec (pencil (word k l)) = spec (pencil (word 0 l)) := by
  rw [evaluate,← cancel_prod,h]
  simp [prod]

variable {l : List Cmd} {i j : Fin 3}

theorem count_roots {p : E[X]} (hp : p ≠ 0) {t : Set ℕ}
    (ht : ∀ k ∈ t, eval (k : E) p = 0) : t.Finite ∧ t.ncard ≤ p.natDegree := by
  have he : (fun k : ℕ => (k : E)) '' t ⊆ (↑p.roots.toFinset : Set E) := by
    rintro _ ⟨k,hk,rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (ht k hk))
  have hi : Function.Injective (fun k : ℕ => (k : E)) := Nat.cast_injective
  have hf := p.roots.toFinset.finite_toSet
  refine ⟨(hf.subset he).of_finite_image hi.injOn,?_⟩
  have hh := Set.ncard_le_ncard he hf
  rw [Set.ncard_image_of_injective t hi,Set.ncard_coe_finset] at hh
  exact hh.trans (p.roots.toFinset_card_le.trans (card_roots' _))

theorem count_entries (hn : ¬ flat l) (i j : Fin 3) :
    let t := {k : ℕ | pencil (word k l) i j = 0}
    t.Finite ∧ t.ncard ≤ (cancel (axes l)).length := by
  obtain ⟨hp,hd⟩ := test_degree hn i j
  rw [← hd]
  apply count_roots hp
  intro k hk
  change pencil (word k l) i j = 0 at hk
  rw [test_eval,hk,map_zero]

theorem flat_of_infinite (hi : {k : ℕ | pencil (word k l) i j = 0}.Infinite) : flat l :=
  by_contra fun hn => hi (count_entries hn i j).1

theorem entry_flat {k : ℕ} (hk : Ray.width l < 6*k) (h : pencil (word k l) i j = 0) :
    flat l :=
  flat_of_infinite (i := i) (j := j) (Set.infinite_univ.mono fun t _ => Ray.entry_all hk h t)

theorem entry_bound {k : ℕ} (hn : ¬ flat l) (h : pencil (word k l) i j = 0) :
    6*k ≤ Ray.width l := le_of_not_gt (fun hk => hn (entry_flat hk h))

theorem square_bound {k : ℕ} (hn : ¬ flat (l++l)) (h : Square (word k l)) :
    3*k ≤ Ray.width l := by
  have he : pencil (word k (l++l)) 0 1 = 0 := by
    rw [Ray.word_append,pencil_append,← pow_two,h.eq]
    simp [scalar]
  have := entry_bound hn he
  rw [Ray.width_append] at this
  omega

end
end Burau4.Compass.Cusp
