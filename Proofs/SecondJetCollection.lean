import Proofs.FirstJetCollection

/-! Generators and collection for subsequent layers of the free lower central series. -/
namespace Burau4.SecondJet
open scoped commutatorElement
open FirstJet (F a b c d e layer)
open Subgroup

/-- The commutators with each of the two letters normally generate the next layer. -/
theorem next_generators {ι : Type*} {i : ℕ} (u : ι → F)
    (hu : layer i = normalClosure (Set.range u)) :
    layer (i+1) = normalClosure (Set.range (fun z : ι × Bool => ⁅u z.1, FreeGroup.of z.2⁆)) := by
  apply le_antisymm
  · change ⁅layer i, (⊤ : Subgroup F)⁆ ≤ _
    rw [hu]
    apply FirstJet.commutator_le_of_generators
    rintro _ ⟨n,rfl⟩ g hg
    rcases (show g = a ∨ g = b by simpa using hg) with rfl | rfl
    · exact subset_normalClosure ⟨(n,false),rfl⟩
    · exact subset_normalClosure ⟨(n,true),rfl⟩
  · apply normalClosure_le_normal
    rintro _ ⟨⟨n,x⟩,rfl⟩
    apply commutator_mem_commutator _ (mem_top _)
    change u n ∈ layer i; rw [hu]; exact subset_normalClosure ⟨n,rfl⟩

/-- A subgroup containing the next layer and all normal generators of the
current one contains the current layer, even when it is not normal. -/
theorem layer_le {ι : Type*} {i : ℕ} (u : ι → F)
    (hu : layer i = normalClosure (Set.range u)) (H : Subgroup F)
    (hs : ∀ j, u j ∈ H) (next : layer (i+1) ≤ H) : layer i ≤ H := by
  rw [hu]
  apply (Subgroup.closure_le H).mpr
  intro z hz
  obtain ⟨s,⟨j,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hz
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  have hu' : u j ∈ layer i := hu ▸ subset_normalClosure ⟨j,rfl⟩
  have hcomm := next (commutator_mem_commutator hu' (mem_top g))
  rw [← hg]
  simpa [commutatorElement_def,mul_assoc] using H.mul_mem (H.inv_mem hcomm) (hs j)

def wordThree (i : Bool) : F := if i then e else d
def wordFour (i : Bool × Bool) : F := ⁅wordThree i.1, FreeGroup.of i.2⁆
def wordFive (i : (Bool × Bool) × Bool) : F := ⁅wordFour i.1, FreeGroup.of i.2⁆
def wordSix (i : ((Bool × Bool) × Bool) × Bool) : F := ⁅wordFive i.1, FreeGroup.of i.2⁆

theorem generate_three : layer 2 = normalClosure (Set.range wordThree) := by
  rw [FirstJet.layer_two]
  congr 1
  ext g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  · rintro ⟨i,rfl⟩
    cases i <;> simp [wordThree]

theorem generate_four : layer 3 = normalClosure (Set.range wordFour) :=
  next_generators _ generate_three

theorem generate_five : layer 4 = normalClosure (Set.range wordFive) :=
  next_generators _ generate_four

theorem generate_six : layer 5 = normalClosure (Set.range wordSix) :=
  next_generators _ generate_five


private abbrev Q := F ⧸ layer 4
private abbrev q := QuotientGroup.mk' (layer 4)

private theorem three_centralizes_commutator {w : F} (hw : w ∈ layer 2) (g h : F) :
    Commute (q w) (q ⁅g,h⁆) := by
  have hc (x : Q) : ⁅q w,x⁆ ∈ center Q := by
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective _ x
    rw [← map_commutatorElement]
    exact FirstJet.central_mod_next (i := 3) (commutator_mem_commutator hw (mem_top _))
  let f : Q →* Q := {
    toFun := fun x => ⁅q w,x⁆
    map_one' := by simp
    map_mul' := by
      intro x y
      rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅q w,x⁆ x ⁅q w,y⁆, mem_center_iff.mp (hc y) x]
      simp [mul_assoc] }
  apply commutatorElement_eq_one_iff_commute.mp
  change f (q ⁅g,h⁆) = 1
  rw [map_commutatorElement,map_commutatorElement]
  exact (show Commute (f (q g)) (f (q h)) from (mem_center_iff.mp (hc (q h)) _)).commutator_eq

private theorem mixed_mod_fifth : q (wordFour (true,false)) = q (wordFour (false,true)) := by
  let C := q c
  let A := q a
  let B := q b
  let D := q d
  let E := q e
  let S := q (wordFour (false,true))
  let T := q (wordFour (true,false))
  have hc : c ∈ layer 1 := commutator_mem_commutator (mem_top _) (mem_top _)
  have hd : d ∈ layer 2 := commutator_mem_commutator hc (mem_top _)
  have he : e ∈ layer 2 := commutator_mem_commutator hc (mem_top _)
  have hca : ⁅C,A⁆ = D := (map_commutatorElement ..).symm
  have hcb : ⁅C,B⁆ = E := (map_commutatorElement ..).symm
  have hba : ⁅E,A⁆ = T := (map_commutatorElement ..).symm
  have hab : ⁅D,B⁆ = S := (map_commutatorElement ..).symm
  have centS : S ∈ center Q := FirstJet.central_mod_next (i := 3) (commutator_mem_commutator hd (mem_top _))
  have centT : T ∈ center Q := FirstJet.central_mod_next (i := 3) (commutator_mem_commutator he (mem_top _))
  have ed : Commute D E := three_centralizes_commutator hd c b
  have commC : Commute ⁅C,B*A⁆ C := by
    have h := three_centralizes_commutator
      (show ⁅c,b*a⁆ ∈ layer 2 from commutator_mem_commutator hc (mem_top _)) a b
    change Commute ⁅q c,q b*q a⁆ (q c)
    simpa only [map_commutatorElement,map_mul] using h
  have comm_prod (u v : Q) :
      ⁅C,u*v⁆ = ⁅C,u⁆ * (⁅⁅C,v⁆,u⁆⁻¹ * ⁅C,v⁆) := by
    rw [commutatorElement_mul_right_eq_mul_conj]
    simp [commutatorElement_def, mul_assoc]
  have eqn : ⁅C,A*B⁆ = ⁅C,B*A⁆ := by
    have eqAB : A*B = C*(B*A) := by
      change q a * q b = q ⁅a,b⁆ * (q b * q a)
      rw [map_commutatorElement]
      simp [commutatorElement_def,mul_assoc]
    rw [eqAB, commutatorElement_mul_right_eq_mul_conj, commutatorElement_self, one_mul, ← commC.eq]
    simp
  rw [comm_prod, comm_prod, hca, hcb, hba, hab] at eqn
  have et : Commute E T⁻¹ := mem_center_iff.mp (inv_mem centT) E
  have ds : Commute D S⁻¹ := mem_center_iff.mp (inv_mem centS) D
  rw [← et.eq, ← ds.eq, ← mul_assoc, ← mul_assoc, ed.eq] at eqn
  exact inv_injective (mul_left_cancel eqn)

/-- The two mixed weight-four words agree modulo the fifth lower central subgroup. -/
theorem wordFour_mixed_mod_fifth :
    (QuotientGroup.mk' (layer 4)) (wordFour (true, false)) =
      (QuotientGroup.mk' (layer 4)) (wordFour (false, true)) :=
  mixed_mod_fifth

private def combine {G : Type*} [CommGroup G] (x y z : G) : Multiplicative (ℤ × ℤ × ℤ) →* G where
  toFun p := x^p.toAdd.1 * y^p.toAdd.2.1 * z^p.toAdd.2.2
  map_one' := by simp
  map_mul' p r := by simp [zpow_add]; ac_rfl

/-- Three commutator powers represent every weight-four class modulo γ₅.
The two mixed brackets agree there. -/
theorem collect_four {w : F} (hw : w ∈ layer 3) :
    ∃ (i j k : ℤ) (z : F), z ∈ layer 4 ∧
        w = wordFour (false,false)^i * wordFour (false,true)^j * wordFour (true,true)^k * z := by
  let : CommGroup (center Q) := { (inferInstance : Group (center Q)) with
    mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.2 x) }
  let v (n : Bool × Bool) : center Q :=
    ⟨q (wordFour n), FirstJet.central_mod_next (i := 3) (generate_four ▸ subset_normalClosure ⟨n,rfl⟩)⟩
  let comb := combine (v (false,false)) (v (false,true)) (v (true,true))
  let f := (center Q).subtype.comp comb
  have rep : layer 3 ≤ f.range.comap q := by
    apply layer_le _ generate_four
    · rintro ⟨x,y⟩
      cases x <;> cases y
      · exact ⟨Multiplicative.ofAdd (1,0,0), by simp [f,comb,combine,v]⟩
      · exact ⟨Multiplicative.ofAdd (0,1,0), by simp [f,comb,combine,v]⟩
      · exact ⟨Multiplicative.ofAdd (0,1,0), by simpa [f,comb,combine,v] using mixed_mod_fifth.symm⟩
      · exact ⟨Multiplicative.ofAdd (0,0,1), by simp [f,comb,combine,v]⟩
    · intro s hs
      change q s ∈ f.range
      rw [show q s = 1 from (QuotientGroup.eq_one_iff s).mpr hs]
      exact one_mem _
  obtain ⟨m,hm⟩ := rep hw
  let w₀ := wordFour (false,false)^m.toAdd.1 * wordFour (false,true)^m.toAdd.2.1 * wordFour (true,true)^m.toAdd.2.2
  have eqn : q w₀ = q w := by simpa [w₀,f,comb,combine,v] using hm
  refine ⟨m.toAdd.1,m.toAdd.2.1,m.toAdd.2.2,w₀⁻¹*w,(QuotientGroup.eq_one_iff _).mp ?_,?_⟩
  rotate_left
  · change w = w₀ * (w₀⁻¹*w); simp
  change q (w₀⁻¹*w) = 1
  rw [map_mul, map_inv, eqn, inv_mul_cancel]

end Burau4.SecondJet
