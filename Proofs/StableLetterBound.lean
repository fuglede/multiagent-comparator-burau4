import Proofs.FoldingOrbit
import Mathlib.Algebra.Group.Nat.Even

/-! Transfer a short-cycle exclusion in the Burau orbit graph to a bound on
the stable-letter count of reduced HNN kernel words. -/
namespace Burau4.OrbitGraph

open SimpleGraph

/-- A positive even closed walk with distinct vertices at distance two
has length at least six if every quadrilateral has equal opposite vertices. -/
theorem closed_walk_length_ge_six {V : Type*} {G : SimpleGraph V}
    (hquad : ∀ v₀ v₁ v₂ v₃ : V, G.Adj v₀ v₁ → G.Adj v₁ v₂ →
      G.Adj v₂ v₃ → G.Adj v₃ v₀ → v₀ = v₂ ∨ v₁ = v₃)
    {v : V} (p : G.Walk v v) (hpos : 0 < p.length) (heven : Even p.length)
    (hback : ∀ k, k + 2 ≤ p.length → p.getVert k ≠ p.getVert (k + 2)) :
    6 ≤ p.length := by
  have htwo : p.length ≠ 2 := by
    intro hlen
    apply hback 0 (by omega)
    rw [p.getVert_zero]
    have e := p.getVert_length
    rw [hlen] at e
    exact e.symm
  have hfour : p.length ≠ 4 := by
    intro hlen
    have h0 := p.adj_getVert_succ (i := 0) (by omega)
    have h1 := p.adj_getVert_succ (i := 1) (by omega)
    have h2 := p.adj_getVert_succ (i := 2) (by omega)
    have h3 := p.adj_getVert_succ (i := 3) (by omega)
    have he : p.getVert 4 = p.getVert 0 := by
      rw [p.getVert_zero]
      simpa only [hlen] using p.getVert_length
    change G.Adj (p.getVert 3) (p.getVert 4) at h3
    rw [he] at h3
    rcases hquad _ _ _ _ h0 h1 h2 h3 with e | e
    · exact hback 0 (by omega) e
    · exact hback 1 (by omega) e
  rw [Nat.even_iff] at heven
  omega

end Burau4.OrbitGraph

namespace Burau4.FoldingHNN

open SimpleGraph

abbrev StableReducedWord := HNNExtension.NormalWord.ReducedWord F cEdge aEdge

private abbrev StableTerm := ℤˣ × F

private def stableTerm (x : StableTerm) : F := c ^ (x.1 : ℤ) * vertexEmbedding x.2

private def stableEnd (g : F) (l : List StableTerm) : F :=
  l.foldl (fun x y => x * stableTerm y) g

private theorem stableEnd_eq_prod (g : F) (l : List StableTerm) :
    stableEnd g l = g * (l.map stableTerm).prod := by
  induction l generalizing g with
  | nil => simp [stableEnd]
  | cons x l ih =>
    change stableEnd (g * stableTerm x) l = g * ((x :: l).map stableTerm).prod
    simp [ih, mul_assoc]

private theorem toFree_reduced_prod (w : StableReducedWord) :
    toFree (w.prod edgeEquiv) = vertexEmbedding w.head * (w.toList.map stableTerm).prod := by
  simp [HNNExtension.NormalWord.ReducedWord.prod, map_list_prod, List.map_map,
    Function.comp_def]
  rfl

private theorem coset_mul_vertex (g v : F) : coset (g * vertexEmbedding v) = coset g := by
  symm
  apply QuotientGroup.eq.mpr
  change g⁻¹ * (g * vertexEmbedding v) ∈ H
  simp

private theorem stable_step_adj (g : F) (x : StableTerm) :
    cosetGraph.Adj (coset g) (coset (g * stableTerm x)) := by
  obtain ⟨s,v⟩ := x
  change cosetGraph.Adj (coset g) (coset (g * (c ^ (s : ℤ) * vertexEmbedding v)))
  rw [← mul_assoc, coset_mul_vertex]
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨g, Or.inl ⟨rfl, ?_⟩⟩
    simp
  · refine ⟨g*c⁻¹, Or.inr ⟨?_, ?_⟩⟩ <;> simp [mul_assoc]

private def stableWalk (g : F) (l : List StableTerm) :
    cosetGraph.Walk (coset g) (coset (stableEnd g l)) :=
  match l with
  | [] => .nil
  | x :: tail => .cons (stable_step_adj g x) (stableWalk (g * stableTerm x) tail)

private theorem stableWalk_length (g : F) (l : List StableTerm) :
    (stableWalk g l).length = l.length := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    change (stableWalk (g * stableTerm x) l).length + 1 = l.length + 1
    rw [ih]

private theorem two_step_ne (g : F) (x y : StableTerm)
    (h : x.2 ∈ HNNExtension.toSubgroup cEdge aEdge x.1 → x.1 = y.1) :
    coset g ≠ coset (g * stableTerm x * stableTerm y) := by
  intro he
  let w : StableReducedWord := ⟨1, [x,y], by simpa [List.isChain_cons_cons] using h⟩
  have hw : toFree (w.prod edgeEquiv) ∉ vertexEmbedding.range :=
    nonvertex_of_nonempty w (by simp [w])
  apply hw
  have hc := QuotientGroup.eq.mp he
  change g⁻¹ * (g * stableTerm x * stableTerm y) ∈ H at hc
  simpa [w, ← mul_assoc, toFree_reduced_prod] using hc

private theorem orbit_two_step_ne (g : F) (x y : StableTerm)
    (h : x.2 ∈ HNNExtension.toSubgroup cEdge aEdge x.1 → x.1 = y.1) :
    orbitHom (coset g) ≠ orbitHom (coset (g * stableTerm x * stableTerm y)) := by
  intro he
  apply two_step_ne g x y h
  exact orbitHom_local_injective (coset (g * stableTerm x))
    (stable_step_adj g x).symm (stable_step_adj (g * stableTerm x) y) he

private theorem stableWalk_noBacktrack (g : F) (l : List StableTerm)
    (hchain : l.IsChain fun x y => x.2 ∈ HNNExtension.toSubgroup cEdge aEdge x.1 → x.1 = y.1)
    (i : ℕ) (hi : i + 2 ≤ l.length) :
    ((stableWalk g l).map orbitHom).getVert i ≠
      ((stableWalk g l).map orbitHom).getVert (i + 2) := by
  simp only [Walk.getVert_map]
  induction l generalizing g i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons y l =>
        have hxy := (List.isChain_cons_cons.mp hchain).1
        change orbitHom (coset g) ≠
          orbitHom ((stableWalk (g * stableTerm x * stableTerm y) l).getVert 0)
        rw [Walk.getVert_zero]
        exact orbit_two_step_ne g x y hxy
    | succ i =>
      have ht : l.IsChain fun x y => x.2 ∈ HNNExtension.toSubgroup cEdge aEdge x.1 → x.1 = y.1 :=
        (List.isChain_cons.mp hchain).2
      have hs : i + 2 ≤ l.length := by simp only [List.length_cons] at hi; omega
      change orbitHom ((stableWalk (g * stableTerm x) l).getVert i) ≠
        orbitHom ((stableWalk (g * stableTerm x) l).getVert (i + 2))
      exact ih (g * stableTerm x) ht i hs

/-- Every nonidentity reduced HNN word with identity integral matrix has
at least six stable letters. -/
theorem stable_length_ge_six_of_kernel
    (w : StableReducedWord)
    (hker : rho (foldFree (toFree (w.prod edgeEquiv))) = 1)
    (hne : toFree (w.prod edgeEquiv) ≠ 1) : 6 ≤ w.toList.length := by
  let g := vertexEmbedding w.head
  let q := (stableWalk g w.toList).map orbitHom
  have hend : stableEnd g w.toList = toFree (w.prod edgeEquiv) := by
    rw [stableEnd_eq_prod, toFree_reduced_prod]
  have hstart : g ∈ orbitStabilizer := H_le_orbitStabilizer ⟨w.head, rfl⟩
  have hlast : stableEnd g w.toList ∈ orbitStabilizer := by
    rw [hend]
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change Commute (rho (foldFree (toFree (w.prod edgeEquiv)))) (rho (sigma Gen.s1))
    simp [hker]
  have he : orbitHom (coset (stableEnd g w.toList)) = orbitHom (coset g) := by
    change ((stableEnd g w.toList : F) : Orbit) = (g : Orbit)
    exact QuotientGroup.eq.mpr (orbitStabilizer.mul_mem (orbitStabilizer.inv_mem hlast) hstart)
  have hlist : w.toList ≠ [] := by
    intro hw
    have hh : toFree (w.prod edgeEquiv) ∈ H := by
      rw [toFree_reduced_prod, hw]
      exact ⟨w.head, by simp⟩
    apply hne
    exact HNNVertex.integral_vertex_injOn hh H.one_mem (by simpa using hker)
  let p := q.copy rfl he
  have hlen : p.length = w.toList.length := by
    simp [p, q, stableWalk_length]
  rw [← hlen]
  apply OrbitGraph.closed_walk_length_ge_six opposite_eq_of_orbit_square p
  · rw [hlen]
    exact List.length_pos_iff.mpr hlist
  · exact orbitGraph_even_closed_walk p
  · intro i hi
    rw [hlen] at hi
    simpa [p,q] using stableWalk_noBacktrack g w.toList w.chain i hi

end Burau4.FoldingHNN
