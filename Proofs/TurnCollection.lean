import Proofs.TurnLeading
import Proofs.TurnDrift
import Proofs.ReflectionNormalForm

/-! Collect powers of the first generator on the right, retaining a list
of conjugate-reflection products separated by swaps. -/
namespace Burau4.TurnCollection
open ReflectionWords NormalizedReflectionFrame TurnDegrees
noncomputable section

abbrev G := Extended
abbrev rep := extendedFolded
abbrev embed : F →* G := SemidirectProduct.inl
def a : G := embed (FreeGroup.of false)
def S : G := symbol none
def edge : G := symbol (some true)
def letter (n : ℤ) := a ^ n * edge * a ^ (-n)

theorem SS : S*S = 1 := symbol_mul_self _
theorem EE : edge*edge = 1 := symbol_mul_self _
theorem SE : S*edge = embed (FreeGroup.of true) := swap_times_edge

theorem axis_inv : S * a * S = a⁻¹ := by
  have hu : a*S*a*S = 1 := by
    rw [mul_assoc, show a*S = symbol (some false) from axis_times_swap]
    exact symbol_mul_self _
  rw [← mul_eq_one_iff_eq_inv']
  simpa [mul_assoc] using hu

theorem pass (m : ℤ) : a^m * S = S * a^(-m) := by
  have hi : S⁻¹ = S := (mul_eq_one_iff_eq_inv'.mp SS).symm
  have h : MulAut.conj S a = a⁻¹ := by
    rw [MulAut.conj_apply,hi,axis_inv]
  have e := map_zpow (MulAut.conj S) a m
  rw [h,MulAut.conj_apply,hi,inv_zpow,← zpow_neg] at e
  rw [← e,← mul_assoc,← mul_assoc,SS,one_mul]

@[simp] theorem rep_a : rep a = A := extendedFolded_inl _
@[simp] theorem rep_S : rep S = swap := (extendedFolded_symbol _).trans reflection_none
@[simp] theorem rep_edge : rep edge = E := by
  have h := congrArg rep SE
  rw [map_mul,rep_S,extendedFolded_inl] at h
  rw [E,← h,← mul_assoc,swap_square,one_mul]

@[simp] theorem rep_letter (n : ℤ) : rep (letter n) = atom n := by
  simp [letter,atom]

private theorem letter_sq (n : ℤ) : letter n * letter n = 1 := by
  simp [letter,mul_assoc,← mul_assoc edge edge,EE]

def segment (l : List ℤ) : G := (l.map letter).prod
def path (l : List (List ℤ)) : G := (l.map fun w => segment w * S).prod

@[simp] theorem seg_nil : segment [] = 1 := rfl
@[simp] theorem seg_cons (n : ℤ) (l : List ℤ) :
    segment (n::l) = letter n * segment l := rfl
@[simp] theorem seg_append (l r : List ℤ) :
    segment (l++r) = segment l * segment r := by simp [segment]
@[simp] theorem path_nil : path [] = 1 := rfl
@[simp] theorem path_cons (x : List ℤ) (l : List (List ℤ)) :
    path (x::l) = segment x * S * path l := rfl
@[simp] theorem path_append (l r : List (List ℤ)) :
    path (l++r) = path l * path r := by simp [path]

def mass (l : List (List ℤ)) := l.flatten.length

theorem reduce_size (w : List ℤ) :
    ∃ v : List ℤ, v.IsChain (· ≠ ·) ∧ segment w = segment v ∧ v.length ≤ w.length := by
  induction w with
  | nil => exact ⟨[],by simp,rfl,le_rfl⟩
  | cons i l ih =>
    obtain ⟨v,hv,he,hl⟩ := ih
    rw [seg_cons,he]
    cases v with
    | nil => exact ⟨[i],by simp,rfl,by simp⟩
    | cons j r =>
      by_cases h : i = j
      · subst j
        exact ⟨r,(List.isChain_cons.mp hv).2,by rw [seg_cons,← mul_assoc,letter_sq,one_mul],
          by simp only [List.length_cons] at hl ⊢; omega⟩
      · exact ⟨i::j::r,List.isChain_cons_cons.mpr ⟨h,hv⟩,rfl,Nat.succ_le_succ hl⟩

theorem reduce (w : List ℤ) :
    ∃ v : List ℤ, v.IsChain (· ≠ ·) ∧ segment w = segment v := by
  obtain ⟨v,hv,he,_⟩ := reduce_size w
  exact ⟨v,hv,he⟩

private theorem reduced_block (i : ℤ) (v : List ℤ) (h : (i::v).IsChain (· ≠ ·)) :
    ∃ b : Sharp, b.i = i ∧ rep (segment (i::v)) = b.X := by
  induction v generalizing i with
  | nil => exact ⟨sharpSingle i,rfl,by simp [sharpSingle,single]⟩
  | cons j l ih =>
    obtain ⟨hne,hc⟩ := List.isChain_cons_cons.mp h
    obtain ⟨b,hb,he⟩ := ih j hc
    have hij : (sharpSingle i).j ≠ b.i := by rw [hb]; exact hne
    refine ⟨sharpJoin (sharpSingle i) b hij,rfl,?_⟩
    rw [seg_cons,map_mul,rep_letter,he]
    rfl

theorem segment_block (w : List ℤ) (h : segment w ≠ 1) :
    ∃ b : Sharp, rep (segment w) = b.X := by
  obtain ⟨v,hv,he⟩ := reduce w
  rw [he] at h ⊢
  cases v with
  | nil => exact (h rfl).elim
  | cons i v =>
    obtain ⟨b,_,hb⟩ := reduced_block i v hv
    exact ⟨b,hb⟩

theorem segment_inj (w : List ℤ) (h : rep (segment w) = 1) : segment w = 1 := by
  by_contra hn
  obtain ⟨b,hb⟩ := segment_block w hn
  have he := b.plane.d.hi
  rw [← hb,h,Units.val_one,Matrix.one_apply_eq,ends_one.hi,WithBot.coe_inj] at he
  exact b.plane.high.ne he

theorem fixed_segment (w : List ℤ) : Fixed (rep (segment w)) := by
  induction w with
  | nil => rw [seg_nil,map_one]; exact fixed_one
  | cons i l ih => rw [seg_cons,map_mul,rep_letter]; exact (fixed_atom i).mul ih

theorem fixed_path (l : List (List ℤ)) : Fixed (rep (path l)) := by
  induction l with
  | nil => rw [path_nil,map_one]; exact fixed_one
  | cons x l ih =>
    rw [path_cons,map_mul,map_mul,rep_S]
    exact ((fixed_segment x).mul fixed_swap).mul ih

/-- Number of swaps before any cancellation. -/
def Collected (g : G) (n : ℕ) : Prop :=
  ∃ (l : List (List ℤ)) (w : List ℤ) (m : ℤ),
    l.length = n ∧ g = path l * segment w * a^m

theorem start : Collected 1 0 := ⟨[],[],0,rfl,by simp⟩

theorem Collected.power {g : G} {n : ℕ} (h : Collected g n) (k : ℤ) :
    Collected (g * a^k) n := by
  obtain ⟨l,w,m,rfl,rfl⟩ := h
  exact ⟨l,w,m+k,rfl,by rw [zpow_add,mul_assoc]⟩

theorem Collected.edgeStep {g : G} {n : ℕ} (h : Collected g n) :
    Collected (g * edge) n := by
  obtain ⟨l,w,m,rfl,rfl⟩ := h
  refine ⟨l,w++[m],m,rfl,?_⟩
  rw [seg_append,seg_cons,seg_nil,mul_one,letter,← mul_assoc _ (segment w)]
  simp [mul_assoc]

theorem Collected.cross {g : G} {n : ℕ} (h : Collected g n) :
    Collected (g * S) (n+1) := by
  obtain ⟨l,w,m,rfl,rfl⟩ := h
  exact ⟨l++[w],[],-m,by simp,by simp [mul_assoc,pass]⟩

end
end Burau4.TurnCollection
