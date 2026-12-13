import Proofs.TurnMass
import Proofs.TurnBound
import Proofs.Nielsen

/-! Count each reflection in an arbitrary spelling. The cyclic permutation
of the three reflections induces a Nielsen substitution on the even subgroup. -/
namespace Burau4.TurnCollection
open ReflectionWords NormalizedReflectionFrame Nielsen
noncomputable section

def spelling (L : List Color) : G := (L.map symbol).prod

theorem rep_spelling (L : List Color) : rep (spelling L) = eval L := by
  simp [spelling,eval,map_list_prod,List.map_map,Function.comp_def,rep,extendedFolded_symbol]

def Cost (g : G) (k p : ℕ) : Prop :=
  ∃ (l : List (List ℤ)) (w : List ℤ) (m : ℤ),
    mass l + w.length = k ∧ (l.length + k) % 2 = p % 2 ∧ g = path l * segment w * a^m

private theorem Cost.step {g : G} {k p : ℕ} (h : Cost g k p) (c : Color) :
    Cost (g * symbol c) (k + if c == some true then 1 else 0) (p+1) := by
  obtain ⟨l,w,m,rfl,hp,rfl⟩ := h
  rcases c with _|(_|_)
  · exact ⟨l++[w],[],-m,by simp [mass],by simp; omega,by change _ * S = _; simp [mul_assoc,pass]⟩
  · refine ⟨l++[w],[],-(m+1),by simp [mass],by simp; omega,?_⟩
    rw [← show a*S = symbol (some false) from axis_times_swap,
      ← mul_assoc, mul_assoc _ (a ^ m) a, ← zpow_add_one]
    simp [mul_assoc,pass]
  · refine ⟨l,w++[m],m,by simp [Nat.add_assoc],by simp; omega,?_⟩
    change _ * edge = _
    rw [seg_append,seg_cons,seg_nil,mul_one,letter,← mul_assoc _ (segment w)]
    simp [mul_assoc]

theorem price (L : List Color) : Cost (spelling L) (L.count (some true)) L.length := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨[],[],0,rfl,rfl,by simp [spelling]⟩
  | append_singleton L c ih =>
    simpa [spelling,List.count_cons] using ih.step c

private theorem edge_count (L : List Color) (hn : spelling L ≠ 1)
    (he : rep (spelling L) = 1) : 14 ≤ L.count (some true) := by
  obtain ⟨l,w,m,hk,_,hg⟩ := price L
  rw [hg] at hn he
  obtain ⟨r,hr,ht,_,hp,hu,h⟩ := bounded_path l w m he hn
  exact (mass_ge_fourteen hr ht hp h).trans (hu.trans hk.le)

/-- The three symbols have the universal property of three independent involutions. -/
theorem lift_colors {H : Type*} [Group H] (v : Color → H)
    (hv : ∀ c, v c * v c = 1) : ∃ f : G →* H, ∀ c, f (symbol c) = v c := by
  have inv (c : Color) : (v c)⁻¹ = v c := (mul_eq_one_iff_eq_inv'.mp (hv c)).symm
  obtain ⟨f,ha,hb,hs⟩ := lift_pair (v (some false) * v none) (v none * v (some true))
    (v none) (hv _) (by rw [mul_assoc,mul_assoc,hv,mul_one,mul_inv_rev,inv,inv])
    (by rw [← mul_assoc, hv, one_mul,mul_inv_rev,inv,inv])
  refine ⟨f,?_⟩
  rintro (_|(_|_))
  · exact hs
  · rw [← axis_times_swap,map_mul,ha,hs,mul_assoc,hv,mul_one]
  · apply mul_left_cancel (a := v none)
    rw [← hs,← map_mul,swap_times_edge,hb,hs]


private def cycle : Color → Color
  | none => some false
  | some false => some true
  | some true => none

private theorem cycle_lift :
    ∃ f : G →* G, (∀ L, f (spelling L) = spelling (L.map cycle)) ∧
      ∀ g, rep g = 1 → rep (f g) = 1 := by
  obtain ⟨f,hf⟩ := lift_colors (symbol ∘ cycle) (fun c => symbol_mul_self _)
  have hc : ∀ c, f (symbol c) = symbol (cycle c) := hf
  refine ⟨f,fun L => ?_,?_⟩
  · simp [spelling,map_list_prod,List.map_map,Function.comp_def,hc]
  let φ := Move.leftMultiplySecond.substitute.comp
    (Move.swapBasis.substitute.comp Move.invertFirst.substitute)
  have hφ : f.comp embed = embed.comp φ := by
    have hu : symbol (some false) * S = a := by
      rw [← show a*S = symbol (some false) from axis_times_swap,mul_assoc,SS,mul_one]
    apply FreeGroup.ext_hom
    intro i
    simp only [φ,MonoidHom.comp_apply,Move.substitute_of]
    cases i
    · change f a = embed ((FreeGroup.of false * FreeGroup.of true)⁻¹)
      rw [← hu,show S = symbol none from rfl,map_mul,hc,hc,map_inv,map_mul]
      change edge * symbol (some false) = (a * embed (FreeGroup.of true))⁻¹
      rw [← SE,← mul_assoc,show a*S = symbol (some false) from axis_times_swap,
        mul_inv_rev,show edge⁻¹ = edge from (mul_eq_one_iff_eq_inv'.mp EE).symm,
        show (symbol (some false))⁻¹ = symbol (some false) from
          (mul_eq_one_iff_eq_inv'.mp (symbol_mul_self _)).symm]
    · change f (embed (FreeGroup.of true)) = a
      rw [← swap_times_edge,map_mul,hc,hc]
      exact hu
  intro g h
  obtain ⟨w,rfl,hw⟩ := extended_kernel h
  have he : f (embed w) = embed (φ w) := DFunLike.congr_fun hφ w
  rw [he,extendedFolded_inl]
  exact (rho_eq_one_iff _).mp ((reword_ker [.invertFirst,.swapBasis,.leftMultiplySecond] w).mpr hw)

private theorem cycle_count (L : List Color) :
    (L.map cycle).count (some true) = L.count (some false) ∧
    (L.map cycle).count (some false) = L.count none := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rcases c with _|(_|_) <;> simp [cycle,ih.1,ih.2]

/-- Transfer a lower bound for one color to both others. -/
theorem all_counts {n k : ℕ} {L : List Color}
    (hn : spelling L ^ n ≠ 1) (he : rep (spelling L ^ n) = 1)
    (bound : ∀ M : List Color, M.length = L.length → spelling M ^ n ≠ 1 →
      rep (spelling M ^ n) = 1 → k ≤ M.count (some true)) (c : Color) : k ≤ L.count c := by
  obtain ⟨f,hf,hk⟩ := cycle_lift
  have hc : ((L.map cycle).map cycle).map cycle = L := by
    have h : (fun c => cycle (cycle (cycle c))) = id := by
      funext c
      rcases c with _|(_|_) <;> rfl
    simp [List.map_map,Function.comp_def,h]
  have h₂ : spelling ((L.map cycle).map cycle) ^ n ≠ 1 := by
    intro e
    apply hn
    rw [← hc,← hf,← map_pow,e,map_one]
  have h₁ : spelling (L.map cycle) ^ n ≠ 1 := by
    intro e
    apply h₂
    rw [← hf,← map_pow,e,map_one]
  have e₁ := hk _ he
  rw [map_pow,hf] at e₁
  have e₂ := hk _ e₁
  rw [map_pow,hf] at e₂
  rcases c with _|(_|_)
  · rw [← (cycle_count L).2,← (cycle_count _).1]
    exact bound _ (by simp) h₂ e₂
  · rw [← (cycle_count L).1]
    exact bound _ (by simp) h₁ e₁
  · exact bound _ rfl hn he

/-- Every spelling of a nonidentity element killed by the representation
has at least fourteen occurrences of each color, even before reduction. -/
theorem spelling_counts (L : List Color) (hn : spelling L ≠ 1)
    (he : rep (spelling L) = 1) (c : Color) : 14 ≤ L.count c := by
  apply all_counts (n := 1) (L := L) (by simpa) (by simpa) _ c
  intro M _ h e
  exact edge_count M (by simpa using h) (by simpa using e)

end
end Burau4.TurnCollection
