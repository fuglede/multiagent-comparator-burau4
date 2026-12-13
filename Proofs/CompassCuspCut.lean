import Proofs.CompassCuspTest

/-! Retain all fixed letters, and only the low term of each variable run. The run lengths in this section are independent multiples of three. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section


open Ray (Cmd word slots width shortWord)

def runBase (d : Bool) : PM := if d then projector else qPlane

def clip : List Cmd → PM
  | [] => 1
  | .fixed d :: l => step X d * clip l
  | .grow d _ :: l => runBase d * clip l

def expand (l : List Cmd) := shortWord 1 l

def large (n : ℕ) (l : List Cmd) := ∀ d m, Cmd.grow d m ∈ l → n ≤ 3*m

def Trunc (n : ℕ) (A B : PM) := ∃ U : PM, A - B = (X^n : ℤ[X]) • U

variable {n : ℕ} {A B C D : PM}

theorem Trunc.refl (n : ℕ) (A : PM) : Trunc n A A := ⟨0,by simp⟩

theorem Trunc.mul (h : Trunc n A B) (g : Trunc n C D) : Trunc n (A*C) (B*D) := by
  obtain ⟨U,hu⟩ := h
  obtain ⟨V,hv⟩ := g
  refine ⟨U*C+B*V,?_⟩
  rw [smul_add,← smul_mul_assoc,← mul_smul_comm,← hu,← hv,sub_mul,mul_sub]
  abel

theorem Trunc.entry (h : Trunc n A B) (i j : Fin 3) : X^n ∣ A i j - B i j := by
  obtain ⟨U,hu⟩ := h
  exact ⟨U i j,congrArg (fun Z : PM => Z i j) hu⟩

theorem clip_run (d : Bool) (m : ℕ) (h : n ≤ 3*m) :
    ∃ c : ℤ[X], IsCoprime X c ∧ Trunc n (c • pencil (List.replicate (3*m) d)) (runBase d) := by
  have he : (X^n : ℤ[X]) ∣ tripleScale m := by
    rw [tripleScale,neg_pow,← pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow X h) _
  obtain ⟨c,hc⟩ := he
  have hd : IsCoprime X disc := ⟨1-X,1,by unfold disc; ring⟩
  cases d
  · exact ⟨disc,hd,c • qLine,by rw [q_triples,hc,mul_smul]; exact add_sub_cancel_left _ _⟩
  · exact ⟨(-1)^m * disc,isCoprime_one_right.neg_right.pow_right.mul_right hd,c • planePart,by rw [p_triples,hc,mul_smul]; exact add_sub_cancel_left _ _⟩

theorem cut_unit {l : List Cmd} (h : large n l) : ∃ c : ℤ[X], IsCoprime X c ∧ Trunc n (c • pencil (expand l)) (clip l) := by
  induction l with
  | nil => exact ⟨1,isCoprime_one_right,by rw [one_smul]; exact Trunc.refl _ _⟩
  | cons x l ih =>
    obtain ⟨c,hx,hc⟩ := ih (fun d m hm => h d m (List.mem_cons_of_mem _ hm))
    cases x with
    | fixed d =>
      refine ⟨c,hx,?_⟩
      rw [show expand (.fixed d :: l) = d :: expand l from rfl,pencil_cons,clip,← mul_smul_comm]
      exact (Trunc.refl _ _).mul hc
    | grow d m =>
      have he : expand (.grow d m :: l) = List.replicate (3*m) d ++ expand l := by
        simp [expand,shortWord]
      obtain ⟨a,hy,ha⟩ := clip_run d m (h d m (by simp))
      refine ⟨a*c,hy.mul_right hx,?_⟩
      rw [he,pencil_append,clip,mul_smul,← mul_smul_comm,← smul_mul_assoc]
      exact ha.mul hc

theorem cut {l : List Cmd} (h : large n l) : ∃ c : ℤ[X], Trunc n (c • pencil (expand l)) (clip l) := by
  obtain ⟨c,_,hc⟩ := cut_unit h
  exact ⟨c,hc⟩

end
end Burau4.Compass.Cusp
