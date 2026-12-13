import Proofs.EightTurns
import Proofs.TurnDecoder

/-! Any nontrivial kernel element in the reflection extension needs at
least ten swaps in a collected spelling. -/
namespace Burau4.TurnCollection
open NormalizedReflectionFrame TurnDegrees Matrix LaurentPolynomial
noncomputable section

private def ev : R →+* ℤ := eval₂ (RingHom.id ℤ) (1 : ℤˣ)
private def move (g : G) (v : Fin 3 → ℤ) := (rep g).val.map ev *ᵥ v
private def axis (b : Bool) : Fin 3 → ℤ := if b then ![0,1,0] else ![1,0,0]

private theorem move_mul (g h : G) (v : Fin 3 → ℤ) :
    move (g*h) v = move g (move h v) := by
  simp [move, Matrix.map_mul, mulVec_mulVec]

private theorem move_letter (k : ℤ) (b : Bool) : move (letter k) (axis b) = axis b := by
  obtain ⟨x,y,h,_,_⟩ := A_power k
  obtain ⟨u,v,j,_,_⟩ := A_power (-k)
  have e : (A ^ k * A ^ (-k)).val = 1 := by rw [← zpow_add]; simp
  rw [Units.val_mul,h,j] at e
  have hx : x*u=1 := by simpa using congrArg (fun X : M => X 0 0) e
  have hy : y*v=1 := by simpa using congrArg (fun X : M => X 1 1) e
  have he : ev LaurentNorm.s = 2 := by norm_num [ev,LaurentNorm.s,eval₂_T]
  have ht : ev t = 1 := by simp [ev,t,eval₂_T]
  have hu : ev (T (-1)) = 1 := by simp [ev,eval₂_T]
  have ex := congrArg ev hx
  have ey := congrArg ev hy
  rw [map_mul,map_one] at ex ey
  funext i
  cases b <;> fin_cases i <;>
    simp only [move,rep_letter,atom,Units.val_mul,h,j,E_val] <;>
    norm_num [axis,mulVec,dotProduct,Fin.sum_univ_three,ht,hu,he,ex,ey]

private theorem move_segment (w : List ℤ) (b : Bool) : move (segment w) (axis b) = axis b := by
  induction w with
  | nil => simp [move]
  | cons k w ih => rw [seg_cons,move_mul,ih,move_letter]

private theorem move_swap (b : Bool) : move S (axis b) = axis (!b) := by
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  funext i
  cases b <;> fin_cases i <;> simp [move,hs,axis,mulVec,dotProduct,Fin.sum_univ_three]

private theorem path_parity (l : List (List ℤ)) :
    move (path l) (axis false) = axis (decide (l.length % 2 = 1)) := by
  induction l with
  | nil => simp [move]
  | cons w l ih =>
    rw [path_cons,move_mul,ih,move_mul,move_swap,move_segment]
    congr 1
    simp only [List.length_cons]
    by_cases h : l.length % 2 = 1
    · simp [h,show (l.length+1)%2 ≠ 1 by omega]
    · simp [h,show (l.length+1)%2 = 1 by omega]

private def Bad (g : G) := rep g = 1 ∧ g ≠ 1

private theorem rotate {g h : G} (e : Bad (g*h)) : Bad (h*g) := by
  simp only [Bad,map_mul,ne_eq] at *
  exact ⟨mul_eq_one_comm.mp e.1, fun h => e.2 (mul_eq_one_comm.mp h)⟩

private theorem blocks (l : List (List ℤ)) (h : ∀ w ∈ l, segment w ≠ 1) :
    ∃ B : List Sharp, B.length = l.length ∧ rep (path l) = (B.map Sharp.step).prod := by
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons w l ih =>
    obtain ⟨b,hb⟩ := segment_block w (h w (by simp))
    obtain ⟨B,hB,e⟩ := ih (fun x hx => h x (by simp [hx]))
    exact ⟨b::B,by simp [hB],by simp [hb,e,Sharp.step,turn]⟩

private theorem block_length (l : List Sharp) (he : (l.map Sharp.step).prod = 1)
    (hp : l.length % 2 = 0) (hn : 0 < l.length) : 10 ≤ l.length := by
  by_contra ht
  have h : l.length = 2 ∨ l.length = 4 ∨ l.length = 6 ∨ l.length = 8 := by omega
  rcases h with h|h|h|h
  · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h
    exact two_ne a.toBlock b.toBlock (by simpa [Sharp.step] using he)
  · obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp h
    exact four_ne a.toBlock b.toBlock c.toBlock d.toBlock (by simpa [Sharp.step,mul_assoc] using he)
  · obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro e; simp [e] at h)
    obtain ⟨b,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro e; simp [e] at h)
    obtain ⟨c,d,e,f,rfl⟩ := List.length_eq_four.mp (show l.length = 4 by simpa using h)
    exact six_ne a.toBlock b.toBlock c.toBlock d.toBlock e.toBlock f.toBlock (by simpa [Sharp.step,mul_assoc] using he)
  · obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro e; simp [e] at h)
    obtain ⟨b,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro e; simp [e] at h)
    obtain ⟨c,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro e; simp [e] at h)
    obtain ⟨d,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro e; simp [e] at h)
    obtain ⟨e,f,g,k,rfl⟩ := List.length_eq_four.mp (show l.length = 4 by simpa using h)
    exact eight_ne a b c d e f g k (by simpa [mul_assoc] using he)

private def Witness (k n : ℕ) :=
  ∃ (l : List (List ℤ)) (w : List ℤ), l.length = n ∧ mass l + w.length ≤ k ∧ Bad (path l * segment w)

private theorem minimal {k n : ℕ} (h : Witness k n) (hm : ∀ m < n, ¬ Witness k m) :
    ∃ l : List (List ℤ), l.length = n ∧ mass l ≤ k ∧ Bad (path l) ∧ (∀ w ∈ l, segment w ≠ 1) := by
  obtain ⟨l,w,rfl,ht,hb⟩ := h
  have ex : ∃ v, List.length v = l.length ∧ mass v ≤ k ∧ Bad (path v) := by
    cases l with
    | nil =>
      simp only [path_nil,one_mul] at hb
      exact (hb.2 (segment_inj w hb.1)).elim
    | cons x l =>
      refine ⟨(w++x)::l,rfl,?_,?_⟩
      · simp [mass] at ht ⊢; omega
      simpa only [path_cons,seg_append,mul_assoc] using rotate hb
  obtain ⟨v,hv,hk,he⟩ := ex
  refine ⟨v,hv,hk,he,?_⟩
  intro x hx hz
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hx
  rw [path_append,path_cons,hz,one_mul,← mul_assoc] at he
  have hq := rotate he
  rw [← mul_assoc,← path_append] at hq
  generalize hw : q ++ p = r at hq
  have hr : r.length + 1 = l.length := by
    simp only [← hw,List.length_append,List.length_cons] at hv ⊢
    omega
  cases r using List.reverseRecOn with
  | nil =>
    simp only [path_nil,one_mul] at hq
    have e := hq.1
    rw [rep_S] at e
    have hh := congrArg (fun X : Mˣ => X.val 0 0) e
    change (0 : R) = 1 at hh
    exact zero_ne_one hh
  | append_singleton r y =>
    simp only [List.length_append,List.length_cons,List.length_nil] at hr
    apply hm r.length (by omega)
    refine ⟨r,y,rfl,?_,?_⟩
    · have hsize := congrArg mass hw
      simp [mass] at hk hsize ⊢
      omega
    simpa only [path_append,path_cons,path_nil,mul_one,mul_assoc,SS] using hq

private theorem normalize (l : List (List ℤ)) (hn : ∀ w ∈ l, segment w ≠ 1) :
    ∃ r, Reduced r ∧ r.length = l.length ∧ mass r ≤ mass l ∧ path r = path l := by
  induction l with
  | nil => exact ⟨[],by simp [Reduced],rfl,le_rfl,rfl⟩
  | cons w l ih =>
    obtain ⟨v,hv,he,hs⟩ := reduce_size w
    have hvn : v ≠ [] := by
      intro h
      exact hn w (by simp) (by rw [he,h,seg_nil])
    obtain ⟨r,hr,hl,hm,hp⟩ := ih (fun x hx => hn x (by simp [hx]))
    refine ⟨v::r,?_,by simp [hl],by simp [mass] at hm ⊢; omega,by rw [path_cons,path_cons,he,hp]⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · exact ⟨hvn,hv⟩
    · exact hr x e

/-- Normalization preserves both upper bounds simultaneously. -/
theorem bounded_path (l : List (List ℤ)) (w : List ℤ) (m : ℤ)
    (hk : rep (path l * segment w * a^m) = 1) (hne : path l * segment w * a^m ≠ 1) :
    ∃ r, Reduced r ∧ 10 ≤ r.length ∧ r.length ≤ l.length ∧ r.length % 2 = 0 ∧
      mass r ≤ mass l + w.length ∧ matrixPath r = 1 := by
  classical
  rw [map_mul,map_zpow,rep_a,mul_eq_one_iff_eq_inv,← zpow_neg] at hk
  have hf := (fixed_path l).mul (fixed_segment w)
  rw [← map_mul,hk] at hf
  have hm := neg_eq_zero.mp (drift_zero hf)
  subst m
  simp only [neg_zero,zpow_zero,mul_one] at hk hne
  have ex : ∃ n, Witness (mass l+w.length) n := ⟨_,l,w,rfl,le_rfl,hk,hne⟩
  have hm := Nat.find_min' ex (show Witness _ l.length from ⟨l,w,rfl,le_rfl,hk,hne⟩)
  obtain ⟨v,hv,hu,he,hn⟩ := minimal (Nat.find_spec ex) (fun _ => Nat.find_min ex)
  obtain ⟨r,hr,hl,ht,hp⟩ := normalize v hn
  have heven : v.length % 2 = 0 := by
    by_contra hodd
    have ho : v.length % 2 = 1 := by omega
    have hp := path_parity v
    simp [move,he.1,ho] at hp
    exact (by decide : axis false ≠ axis true) hp
  refine ⟨r,hr,?_,by omega,by omega,ht.trans hu,by rw [← rep_path,hp,he.1]⟩
  obtain ⟨B,hB,hprod⟩ := blocks v hn
  rw [hl,← hB]
  apply block_length B (hprod.symm.trans he.1) (by omega)
  rw [hB]
  exact List.length_pos_iff.mpr (fun e => he.2 (by rw [e,path_nil]))

/-- A nontrivial kernel spelling yields a reduced matrix identity with at
most as many turns. The degree comparisons give the lower bound. -/
theorem collected_path {g : G} {n : ℕ} (h : Collected g n)
    (hk : rep g = 1) (hne : g ≠ 1) :
    ∃ l, Reduced l ∧ 10 ≤ l.length ∧ l.length ≤ n ∧ l.length % 2 = 0 ∧ matrixPath l = 1 := by
  obtain ⟨l,w,m,rfl,rfl⟩ := h
  obtain ⟨r,hr,ht,hu,hp,_,he⟩ := bounded_path l w m hk hne
  exact ⟨r,hr,ht,hu,hp,he⟩

theorem collected_bound {g : G} {n : ℕ} (h : Collected g n)
    (hk : rep g = 1) (hne : g ≠ 1) : 10 ≤ n := by
  obtain ⟨_,_,hl,hu,_⟩ := collected_path h hk hne
  exact hl.trans hu

private theorem collect_free (w : F) : ∃ n, Collected (embed w) n := by
  suffices hh : ∀ (w : F) (g : G) (n : ℕ), Collected g n →
      (∃ m, Collected (g * embed w) m) ∧ (∃ m, Collected (g * (embed w)⁻¹) m) by
    simpa using (hh w 1 0 start).1
  intro x
  induction x using FreeGroup.induction_on with
  | one => intro g n hg; simp; exact ⟨_,hg⟩
  | inv_of x hx =>
    intro g n hg
    rw [map_inv,inv_inv]
    exact (hx g n hg).symm
  | mul x y hx hy =>
    intro g n hg
    rw [map_mul,_root_.mul_inv_rev,← mul_assoc,← mul_assoc]
    obtain ⟨m,hm⟩ := (hx g n hg).1
    obtain ⟨k,hk⟩ := (hy g n hg).2
    exact ⟨(hy _ m hm).1,(hx _ k hk).2⟩
  | of b =>
    intro g n hg
    cases b
    · exact ⟨⟨_,by simpa [a] using hg.power 1⟩,⟨_,by simpa [a] using hg.power (-1)⟩⟩
    · have hS : S⁻¹ = S := (mul_eq_one_iff_eq_inv'.mp SS).symm
      have hE : edge⁻¹ = edge := (mul_eq_one_iff_eq_inv'.mp EE).symm
      rw [← SE,_root_.mul_inv_rev,hS,hE,← mul_assoc,← mul_assoc]
      exact ⟨⟨_,hg.cross.edgeStep⟩,⟨_,hg.edgeStep.cross⟩⟩

/-- A purely matrix criterion with no upper bound on the number of turns
or the number of conjugated edge reflections in a turn. -/
theorem faithful_iff_turns :
    Faithful ↔ ∀ l, Reduced l → 10 ≤ l.length → l.length % 2 = 0 → matrixPath l ≠ 1 := by
  constructor
  · intro hf l hr hl _ he
    obtain ⟨b,hb,hk⟩ := unfaithful_of_path l hr (by intro h; simp [h] at hl) he
    exact hb (hf (hk.trans (map_one rho).symm))
  · intro ht
    apply faithful_iff_free.mpr
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hw
    change w = 1
    by_contra hn
    obtain ⟨n,h⟩ := collect_free w
    have hk : rep (embed w) = 1 := by
      rw [ReflectionWords.extendedFolded_inl]
      exact (rho_eq_one_iff _).mp hw
    have hne : embed w ≠ 1 :=
      fun he => hn (SemidirectProduct.inl_injective (he.trans (map_one embed).symm))
    obtain ⟨l,hr,hl,_,hp,he⟩ := collected_path h hk hne
    exact ht l hr hl hp he

end
end Burau4.TurnCollection
