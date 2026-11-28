import Proofs.FoldingCosetGraph
import Proofs.HNNVertexFaithfulness
import Proofs.OrbitGraphForest
import Proofs.Reduction
import Proofs.KernelFilters
import Proofs.SingleEntry
import Mathlib.Algebra.Group.Nat.Even

/-! The orbit graph of the first Burau half-twist and the forest criterion. -/
namespace Burau4.FoldingHNN

open Gen Matrix SimpleGraph
open scoped Pointwise

private abbrev b : F := c
private abbrev first : Braid := sigma s1
private noncomputable abbrev representation : F →* Mˣ := rho.comp foldFree

/-- A vertex stabilizer is the centralizer of the first half-twist matrix
inside the folding free group. -/
noncomputable def orbitStabilizer : Subgroup F :=
  (Subgroup.centralizer {rho first}).comap representation

private theorem stabilizer_spec {x : F} : x ∈ orbitStabilizer ↔
    Commute (representation x) (rho first) := Subgroup.mem_centralizer_singleton_iff

private theorem braid_commute_a : Commute first foldA := by
  exact mul_inv_eq_iff_eq_mul.mp conj_s1_foldA

private theorem braid_commute_c : Commute first (foldB⁻¹ * foldA * foldB) := by
  apply mul_inv_eq_iff_eq_mul.mp
  change MulAut.conj first (foldB⁻¹ * foldA * foldB) = foldB⁻¹ * foldA * foldB
  rw [map_mul, map_mul, map_inv, conj_s1_foldB, conj_s1_foldA]
  group

/-- The whole HNN vertex group fixes the first Burau half-twist. -/
theorem H_le_orbitStabilizer : H ≤ orbitStabilizer := by
  change vertexEmbedding.range ≤ orbitStabilizer
  rw [HNNVertexLift.vertexEmbedding_range]
  rw [Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · apply stabilizer_spec.mpr
    simpa [a] using braid_commute_a.symm.map rho
  · apply stabilizer_spec.mpr
    simpa [a, c] using braid_commute_c.symm.map rho

private theorem braid_b_transport : foldB * first * foldB⁻¹ = sigma s3 := by
  calc
    _ = foldA * (foldA⁻¹ * foldB) * first * foldB⁻¹ := by group
    _ = foldA * first := by rw [← conj_s1_foldB, MulAut.conj_apply]; group
    _ = _ := by simp [foldA]

private theorem b_not_mem_orbitStabilizer : b ∉ orbitStabilizer := by
  intro hb
  have h : Commute (rho foldB) (rho first) := by
    simpa [c] using stabilizer_spec.mp hb
  have he : rho (sigma s3) = rho first := by
    rw [← braid_b_transport, map_mul, map_mul, map_inv, h.eq]
    simp [mul_assoc]
  have hmat := congrArg (fun U : Mˣ => U.val 0 1) he
  simp [rho_sigma, genMatrix] at hmat

/-- Vertices of the Burau orbit graph can be represented by cosets of the
matrix stabilizer of the first half-twist. -/
abbrev Orbit := F ⧸ orbitStabilizer

noncomputable abbrev orbitGraph : SimpleGraph Orbit := stableLetterGraph orbitStabilizer b_not_mem_orbitStabilizer

/-- The vertex map induced by the folding representation. -/
noncomputable def orbitMap : Coset → Orbit := Quotient.map' id fun _ _ h =>
  (QuotientGroup.leftRel_apply (s := orbitStabilizer)).mpr
    (H_le_orbitStabilizer ((QuotientGroup.leftRel_apply (s := H)).mp h))

/-- Neighboring vertices of the folding coset graph remain adjacent in the
Burau orbit graph. -/
noncomputable def orbitHom : cosetGraph →g orbitGraph where
  toFun := orbitMap
  map_rel' := by
    rintro x y ⟨g, ⟨hx,hy⟩|⟨hx,hy⟩⟩
    · exact ⟨g, Or.inl ⟨congrArg orbitMap hx, congrArg orbitMap hy⟩⟩
    · exact ⟨g, Or.inr ⟨congrArg orbitMap hx, congrArg orbitMap hy⟩⟩

private def edgeStep (i : Bool) : F := if i then b⁻¹ else b

private theorem label_base_neighbor {x : Coset} (h : cosetGraph.Adj (coset 1) x) :
    ∃ (w : F) (i : Bool), x = coset (vertexEmbedding w * edgeStep i) := by
  obtain ⟨_, ⟨w, rfl⟩, hp | hm⟩ := (cosetGraph_adj_base x).mp h
  · exact ⟨w, false, hp⟩
  · exact ⟨w, true, hm⟩

private theorem edge_conj_vertex (i : Bool) :
    (edgeStep i)⁻¹ * vertexEmbedding (FreeGroup.of i) * edgeStep i ∈ H := by
  cases i
  · change c⁻¹ * vertexEmbedding a * c ∈ H
    rw [vertexEmbedding_a, ← vertexEmbedding_c]
    exact ⟨c, rfl⟩
  · change (c⁻¹)⁻¹ * vertexEmbedding c * c⁻¹ ∈ H
    rw [inv_inv, vertexEmbedding_c]
    have he : c * (c⁻¹ * a * c) * c⁻¹ = a := by group
    rw [he, ← vertexEmbedding_a]
    exact ⟨a, rfl⟩

private theorem edge_conj_power (i : Bool) {w : F} (hw : w ∈ Subgroup.zpowers (FreeGroup.of i)) :
    (edgeStep i)⁻¹ * vertexEmbedding w * edgeStep i ∈ H := by
  obtain ⟨n, hn⟩ := hw
  rw [← hn, map_zpow]
  have hg : MulAut.conj ((edgeStep i)⁻¹) (vertexEmbedding (FreeGroup.of i)) ∈ H := by
    simpa [MulAut.conj_apply] using edge_conj_vertex i
  have hn := H.zpow_mem hg n
  rw [← map_zpow] at hn
  simpa [MulAut.conj_apply] using hn

private theorem orbitHom_smul (g : F) (v : Coset) : orbitHom (g • v) = g • orbitHom v := by
  induction v using QuotientGroup.induction_on
  rfl

/-- Projective separation of the two transverse directions implies local
injectivity of the orbit map. -/
private theorem local_injective_of_comparison
    (hcompare : ∀ (i j : Bool) (w : F),
      (edgeStep i)⁻¹ * vertexEmbedding w * edgeStep j ∈ orbitStabilizer →
      ∃ k : ℚ, k ≠ 0 ∧ (FreeGroup.lift HNNVertexLift.generator w).val *ᵥ
        HNNVertex.edgeVector j = k • HNNVertex.edgeVector i) :
    ∀ v, Set.InjOn orbitHom (cosetGraph.neighborSet v) := by
  have hbase : Set.InjOn orbitHom (cosetGraph.neighborSet (coset 1)) := by
    intro x hx y hy hxy
    obtain ⟨u, i, rfl⟩ := label_base_neighbor hx
    obtain ⟨v, j, rfl⟩ := label_base_neighbor hy
    have hsame : (edgeStep i)⁻¹ * vertexEmbedding (u⁻¹ * v) * edgeStep j ∈ orbitStabilizer := by
      have e : ((vertexEmbedding u * edgeStep i : F) : Orbit) =
          ((vertexEmbedding v * edgeStep j : F) : Orbit) := hxy
      simpa [_root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.mp e
    have ⟨hji, hpow⟩ := (HNNVertex.projective_edge_orbit_iff j i (u⁻¹ * v)).mp
      (hcompare i j (u⁻¹ * v) hsame)
    subst j
    apply QuotientGroup.eq.mpr
    simpa [_root_.mul_inv_rev, mul_assoc] using edge_conj_power i hpow
  intro z x hx y hy he
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  have hx' : cosetGraph.Adj (coset 1) (g⁻¹ • x) := by
    have e := (translateCoset g⁻¹).map_adj (show cosetGraph.Adj (coset g) x from hx)
    change cosetGraph.Adj (g⁻¹ • coset g) (g⁻¹ • x) at e
    simpa [smul_coset] using e
  have hy' : cosetGraph.Adj (coset 1) (g⁻¹ • y) := by
    have e := (translateCoset g⁻¹).map_adj (show cosetGraph.Adj (coset g) y from hy)
    change cosetGraph.Adj (g⁻¹ • coset g) (g⁻¹ • y) at e
    simpa [smul_coset] using e
  have he' : orbitHom (g⁻¹ • x) = orbitHom (g⁻¹ • y) := by rw [orbitHom_smul, orbitHom_smul, he]
  exact (MulAction.injective g⁻¹) (hbase hx' hy' he')

private def edgeScale (i : Bool) : ℚ := if i then 3/4 else 1/2

private theorem edgeScale_ne (i : Bool) : edgeScale i ≠ 0 := by
  cases i <;> norm_num [edgeScale]

private theorem project_edgeStep (i : Bool) :
    HNNVertexLift.project (HNNVertexLift.firstColumn (edgeStep i)) =
      edgeScale i • HNNVertex.edgeVector i := by
  cases i
  · exact HNNVertexLift.project_b_firstColumn
  · exact HNNVertexLift.project_b_inv_firstColumn

/-- Distinct neighbors of a coset remain distinct in the Burau orbit. -/
theorem orbitHom_local_injective : ∀ v, Set.InjOn orbitHom (cosetGraph.neighborSet v) := by
  apply local_injective_of_comparison
  intro i j w hw
  have h : Commute (rho (foldFree ((edgeStep i)⁻¹ * (vertexEmbedding w * edgeStep j))))
      (rho (sigma s1)) := by simpa [mul_assoc] using stabilizer_spec.mp hw
  obtain ⟨k,hk,e⟩ := HNNVertexLift.projected_columns_proportional
    (edgeStep i) (vertexEmbedding w * edgeStep j) h
  rw [HNNVertexLift.project_firstColumn_vertex_mul, project_edgeStep j, project_edgeStep i,
    Matrix.mulVec_smul, smul_smul] at e
  refine ⟨k * edgeScale i / edgeScale j, div_ne_zero (mul_ne_zero hk (edgeScale_ne i))
    (edgeScale_ne j), ?_⟩
  funext n
  have en := congrFun e n
  simp only [Pi.smul_apply, smul_eq_mul] at en ⊢
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (edgeScale_ne j)).mpr
  exact (mul_comm _ _).trans en


/-- Acyclicity of the Burau orbit graph implies integral four-strand
faithfulness. -/
theorem faithfulness_of_forest (hforest : orbitGraph.IsAcyclic) : Faithful := by
  have hinj := OrbitGraph.injective_of_forest orbitHom cosetGraph_connected hforest
    orbitHom_local_injective
  apply faithful_iff_free.mpr
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  have hker : representation x = 1 := hx
  have hstab : x ∈ orbitStabilizer := stabilizer_spec.mpr (by simp [hker])
  have e : orbitHom (coset 1) = orbitHom (coset x) :=
    QuotientGroup.eq.mpr (by simpa using hstab)
  have hH : x ∈ H := by simpa using QuotientGroup.eq.mp (hinj e)
  have h1 : (1 : F) ∈ H := H.one_mem
  exact Subgroup.mem_bot.mpr (HNNVertex.integral_vertex_injOn hH h1 (by simp [hker]))

private def edgePermutation (i : Bool) : Equiv.Perm (Fin 4) :=
  genPermutation (if i then s3 else s1)

private theorem edgePermutation_injective : Function.Injective edgePermutation := by decide

private abbrev transportPermutation (w : F) : MulAut (Equiv.Perm (Fin 4)) :=
  MulAut.conj (permutation (foldFree w))

private theorem transportPermutation_mul (x y : F) (p : Equiv.Perm (Fin 4)) :
    transportPermutation (x*y) p = transportPermutation x (transportPermutation y p) := by
  simp [MulAut.conj_apply, _root_.mul_inv_rev, mul_assoc]

private theorem transportPermutation_letter (i s j : Bool) :
    transportPermutation (if s then FreeGroup.of i else (FreeGroup.of i)⁻¹)
      (edgePermutation j) = edgePermutation (if i then !j else j) := by
  cases i <;> cases s <;> cases j <;>
    simp [MulAut.conj_apply, edgePermutation, foldA, foldB, genPermutation, _root_.mul_inv_rev] <;>
    decide

private theorem transportPermutation_pair (w : F) (j : Bool) :
    ∃ i, transportPermutation w (edgePermutation j) = edgePermutation i := by
  induction w using FreeGroup.induction_on generalizing j with
  | one => exact ⟨j, by simp⟩
  | of i =>
    exact ⟨if i then !j else j, by simpa using transportPermutation_letter i true j⟩
  | inv_of i _ =>
    exact ⟨if i then !j else j, by simpa using transportPermutation_letter i false j⟩
  | mul u v hu hv =>
    obtain ⟨k, hk⟩ := hv j
    rw [transportPermutation_mul, hk]
    exact hu k

private theorem permutation_eq_of_rho_eq {x y : Braid} (h : rho x = rho y) :
    permutation x = permutation y := by
  have h₀ : rho (x⁻¹*y) = 1 := by simp [h]
  have hp := permutation_eq_one_of_rho_eq_one h₀
  exact inv_mul_eq_one.mp (by simpa only [map_mul, map_inv] using hp)

private theorem transportPermutation_first_fixed {w : F} (hw : w ∈ orbitStabilizer) :
    transportPermutation w (edgePermutation false) = edgePermutation false := by
  have hr : Commute (rho (foldFree w)) (rho first) := stabilizer_spec.mp hw
  have hp : permutation (foldFree w * first) = permutation (first * foldFree w) :=
    permutation_eq_of_rho_eq (by simpa only [map_mul] using hr.eq)
  simp only [map_mul] at hp
  change MulAut.conj (permutation (foldFree w)) (genPermutation s1) = genPermutation s1
  rw [← permutation_sigma s1, MulAut.conj_apply, hp, mul_assoc, mul_inv_cancel, mul_one]

private def orbitWordColor (w : F) : Bool :=
  decide (transportPermutation w (edgePermutation false) = edgePermutation true)

private theorem orbitWordColor_respects {x y : F}
    (h : (QuotientGroup.leftRel orbitStabilizer).r x y) : orbitWordColor x = orbitWordColor y := by
  have hw := (QuotientGroup.leftRel_apply (s := orbitStabilizer)).mp h
  have he : transportPermutation y (edgePermutation false) =
      transportPermutation x (edgePermutation false) := by
    calc
      _ = transportPermutation (x * (x⁻¹*y)) (edgePermutation false) := by simp
      _ = _ := by rw [transportPermutation_mul, transportPermutation_first_fixed hw]
  exact congrArg (fun p : Equiv.Perm (Fin 4) => decide (p = edgePermutation true)) he.symm

private theorem orbitWordColor_flip (g : F) : orbitWordColor (g*b) ≠ orbitWordColor g := by
  obtain ⟨i, hi⟩ := transportPermutation_pair g false
  obtain ⟨j, hj⟩ := transportPermutation_pair g true
  have hne : i ≠ j := by
    intro he
    subst j
    have e := (transportPermutation g).injective (hi.trans hj.symm)
    exact Bool.false_ne_true (edgePermutation_injective e)
  have hb : transportPermutation b (edgePermutation false) = edgePermutation true := by
    simpa [c] using transportPermutation_letter true true false
  have hgb : transportPermutation (g*b) (edgePermutation false) = edgePermutation j := by
    rw [transportPermutation_mul, hb, hj]
  cases i <;> cases j <;>
    simp_all [orbitWordColor, edgePermutation_injective.eq_iff]

/-- The conjugated transposition of the first two strands labels the two
colors of the Burau orbit graph. -/
noncomputable def orbitColor : Orbit → Bool :=
  Quotient.lift orbitWordColor (fun _ _ h => orbitWordColor_respects h)

theorem orbitColor_ne_of_adj {x y : Orbit} (h : orbitGraph.Adj x y) :
    orbitColor x ≠ orbitColor y := by
  rcases h with ⟨g, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact (orbitWordColor_flip g).symm
  · exact orbitWordColor_flip g

private theorem orbitWalk_even_iff_color_eq {x y : Orbit} (w : orbitGraph.Walk x y) :
    Even w.length ↔ orbitColor x = orbitColor y := by
  induction w with
  | nil => simp
  | @cons x y z h w ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih]
    have hxy := orbitColor_ne_of_adj h
    cases hx : orbitColor x <;> cases hy : orbitColor y <;> cases hz : orbitColor z <;>
      simp_all

/-- Every closed walk in the Burau orbit graph has even length. -/
theorem orbitGraph_even_closed_walk {v : Orbit} (w : orbitGraph.Walk v v) : Even w.length :=
  (orbitWalk_even_iff_color_eq w).2 rfl


private theorem commute_of_orbit_eq {x y : F} (e : (x : Orbit) = (y : Orbit)) :
    Commute (rho ((foldFree x)⁻¹ * foldFree y)) (rho (sigma s1)) := by
  simpa [map_mul, map_inv] using stabilizer_spec.mp (QuotientGroup.eq.mp e)

private theorem axisPairing_of_orbit_adj {x y : F} (h : orbitGraph.Adj (x : Orbit) (y : Orbit)) :
    SingleEntry.axisPairing (foldFree x) (foldFree y) = 0 := by
  rcases h with ⟨g, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · apply SingleEntry.axisPairing_zero_of_representatives
      (commute_of_orbit_eq hx.symm) (commute_of_orbit_eq hy.symm)
    simpa [c, SingleEntry.axisPairing_base_forward] using
      SingleEntry.axisPairing_translate (foldFree g) 1 foldB
  · apply SingleEntry.axisPairing_zero_of_representatives
      (commute_of_orbit_eq hx.symm) (commute_of_orbit_eq hy.symm)
    simpa [c, SingleEntry.axisPairing_base_backward] using
      SingleEntry.axisPairing_translate (foldFree g) foldB 1

private theorem pairing_translate (g x y : F) :
    SingleEntry.axisPairing (foldFree (g*x)) (foldFree (g*y)) =
      SingleEntry.axisPairing (foldFree x) (foldFree y) := by
  simp only [map_mul, SingleEntry.axisPairing_translate]

private theorem orbit_square_with_base (g : F) (x y : Orbit)
    (h₁ : orbitGraph.Adj ((g*b : F) : Orbit) x)
    (h₂ : orbitGraph.Adj x y) (h₃ : orbitGraph.Adj (g : Orbit) y) :
    (g : Orbit) = x ∨ ((g*b : F) : Orbit) = y := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
  have h1 := axisPairing_of_orbit_adj h₁
  have h2 := axisPairing_of_orbit_adj h₂
  have h3 := axisPairing_of_orbit_adj h₃
  rw [← pairing_translate g⁻¹ (g*b) u] at h1
  rw [← pairing_translate g⁻¹ u v] at h2
  rw [← pairing_translate g⁻¹ g v] at h3
  have h1' : SingleEntry.axisPairing foldB (foldFree (g⁻¹*u)) = 0 := by
    simpa [c] using h1
  have h3' : SingleEntry.axisPairing 1 (foldFree (g⁻¹*v)) = 0 := by
    simpa using h3
  rcases SingleEntry.axis_base_square _ _ h1' h3' h2 with h | h
  · left
    exact QuotientGroup.eq.mpr (stabilizer_spec.mpr h)
  · right
    apply QuotientGroup.eq.mpr
    apply stabilizer_spec.mpr
    simpa [c, _root_.mul_inv_rev, mul_assoc] using h

/-- Every quadrilateral of translated axes has a coinciding opposite pair.
In particular the Burau orbit graph has no simple four-cycle. -/
theorem opposite_eq_of_orbit_square (x₀ x₁ x₂ x₃ : Orbit)
    (h01 : orbitGraph.Adj x₀ x₁) (h12 : orbitGraph.Adj x₁ x₂)
    (h23 : orbitGraph.Adj x₂ x₃) (h30 : orbitGraph.Adj x₃ x₀) :
    x₀ = x₂ ∨ x₁ = x₃ := by
  rcases h01 with ⟨g, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact orbit_square_with_base g x₂ x₃ h12 h23 h30.symm
  · exact (orbit_square_with_base g x₃ x₂ h30.symm h23.symm h12).symm

end Burau4.FoldingHNN
