import Proofs.CompassLeadingAlternating

/-! One successful pair scan excludes a cut even when the opposite arc passes only the original scan. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

open NormalizedReflectionFrame Flank

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}

theorem cut_output (h : Kernel (v++w)) :
    output (Y v)=output (Y (reverseSigns w)) := by
  have t := kernel_eq h
  rw [Y_append,map_mul,map_mul] at t
  apply output_equal
  rw [Y_reverse,map_inv,map_inv]
  exact eq_inv_of_mul_eq_one_left t

theorem cannot_meet (h : Kernel (v++w)) (b : Bool) :
    passes b v=false ∨ succeeds b (reverseSigns w)=false := by
  by_cases a : passes b v=true
  · right
    apply Bool.eq_false_iff.mpr
    intro c
    have e := scan_unique a c (cut_output h)
    apply h.1
    rw [Y_append,e,Y_reverse,inv_mul_cancel]
  exact .inl (Bool.eq_false_iff.mpr a)

theorem first_difference (a : succeeds b v=true) (d : succeeds b w=true)
    (e : output (Y v)=output (Y w)) (n : v≠w) :
    ∃ (u : Walk) (p q : Parity.Letter) (r s : Walk),
      v=u++p::r ∧ w=u++q::s ∧ p.2≠q.2 ∧
      saved b p r=some (topPair b (p::r)) ∧
      saved b q s=some (topPair b (p::r)) := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => contradiction
    | cons q w => exact ((above_empty d).ne (same_height e _)).elim
  | cons p v ih =>
    cases w with
    | nil => exact ((above_empty a).ne (same_height e.symm _)).elim
    | cons q w =>
      by_cases t : p=q
      · subst q
        obtain ⟨i,f⟩ := p
        rw [Y_cons,Y_cons] at e
        obtain ⟨u,j,k,r,s,h,g,m⟩ := ih (succeeds_tail a) (succeeds_tail d)
          (output_cancel _ e) (fun z => n (congrArg _ z))
        exact ⟨(i,f)::u,j,k,r,s,congrArg _ h,congrArg _ g,m⟩
      have g : topPair b (p::v)=topPair b (q::w) := by
        rw [topPair,topPair,Descent.edge,Descent.edge,same_height e,observed,observed,e]
      refine ⟨[],p,q,v,w,rfl,rfl,fun x => t (same_sign_level (rises a).le
        (rises d).le x e),alternative a (rises d) e t,?_⟩
      rw [g]
      exact alternative d (rises a) e.symm (Ne.symm t)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
