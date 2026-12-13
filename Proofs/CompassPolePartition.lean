import Proofs.CompassPoleTone

/-! An integer partition obstruction with arbitrary vertex factors between the displayed powers. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


abbrev Powers := List (ℤ × ℤ)

inductive Spells : Powers → F2 → Prop
  | start : Spells [] 1
  | step {l x u} (i k : ℤ) (hu : u ∈ H) (h : Spells l x) :
      Spells ((i,k)::l) (generator i k*u*x)

def total (l : Powers) := (l.map fun ik => ik.2 * penalty ik.1).sum

theorem Spells.stats {l x} (h : Spells l x) : ∃ s, Correct x s ∧ s.p = total l := by
  induction h with
  | start => exact ⟨_,correct_one,rfl⟩
  | step i k hu _ ih =>
    obtain ⟨s,a,b⟩ := ih
    obtain ⟨_,_,u⟩ := inner_correct hu
    exact ⟨_,((correct_gen i k).mul u).mul a,by simp [combine,entry,innerStats,b,total]⟩

def Allows (k : ℤ) (l : Powers) :=
  ∀ c ∈ l, parity k = 1 → parity c.2 = 1

def weights (k : ℤ) (l : Powers) :=
  l.map fun ik => |tone k (datum ik.1 ik.2)|

def Splits : List ℤ → ℤ → Prop
  | [], t => t = 0
  | w::ws, t => Splits ws (t-w) ∨ Splits ws (t+w)

theorem weight (k i l : ℤ) (h : parity k=1 → parity l=1) :
    |tone k (datum i l)| =
      if parity k=1 then 2*|l| *spanN i else if parity l=1 then 0 else 2*spanN i := by
  split
  next e =>
    have u := tone_gen i (show Signed l l from .inl rfl)
    rw [tone,scale,ite_eq_left (h e),ite_eq_left (h e)] at u
    rwa [tone,ite_eq_left e]
  next e =>
    rw [tone,ite_eq_right e]
    rcases signs l with f|f <;> simp [datum,block,f,spanN,abs_mul]; ring

theorem Spells.part {l x} (h : Spells l x) {k : ℤ} (e : Allows k l) :
    ∃ s, Reads x s ∧ (s.e=1 ∨ s.e= -1) ∧ quiet k s ∧ Splits (weights k l) (tone k s) := by
  induction h with
  | start =>
    exact ⟨_,reads_one,.inl rfl,fun _ => ⟨rfl,rfl⟩,by simp [weights,Splits,tone,blank]⟩
  | @step l x u i m hu _ ih =>
    obtain ⟨s,a,b,c,d⟩ := ih (fun p hp => e p (List.mem_cons_of_mem _ hp))
    obtain ⟨M,j,_,v⟩ := vertex_data hu
    have hg : quiet k (datum i m) := by
      intro hk
      have hm : parity m=1 := e (i,m) (List.mem_cons_self ..) hk
      simp [datum,block,hm]
    have hv : quiet k (insideData (parity M) M j) := fun _ => ⟨rfl,rfl⟩
    refine ⟨_,((reads_gen i m).mul v).mul a,?_,(hg.mul hv).mul c,?_⟩
    · simp only [join,datum,block,insideData]
      rcases signs m with f|f <;> rcases signs M with g|g <;> rw [f,g] <;> omega
    · have he : |tone k (join (datum i m) (insideData (parity M) M j))*s.e| =
          |tone k (datum i m)| := by
        rw [abs_mul,tone_suffix hg (signs M)]
        rcases b with b|b <;> simp [b]
      rw [tone_join (hg.mul hv),weights,List.map_cons,Splits,← he]
      rcases le_total 0 (tone k (join (datum i m) (insideData (parity M) M j))*s.e) with he|he
      · left; rw [abs_of_nonneg he,add_sub_cancel_left]; exact d
      · right; rw [abs_of_nonpos he,← sub_eq_add_neg,add_sub_cancel_left]; exact d

theorem partition {l x} (h : Spells l x) {k : ℤ} (e : Allows k l)
    (a : accepts (vec x)) : total l = 0 ∧ Splits (weights k l) 0 := by
  obtain ⟨_,s,t⟩ := h.stats
  obtain ⟨_,u,_,v,w⟩ := h.part e
  rw [tone_zero v (u.check a)] at w
  exact ⟨t.symm.trans (s.test a).1,w⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
