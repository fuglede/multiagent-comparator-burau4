import Proofs.CompassLeadingSwitch

/-! An infinite family readable against all words climbing at the lower end. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

def switches (p q : Parity.Letter) := p.2≠q.2 ∧ p.1≠q.1

variable {b : Bool} {v w : Walk} {p q : Parity.Letter}

theorem stable.switch (a : stable b q w) (g : switches p q) : stable b p (q::w) := by
  obtain ⟨t,h,f⟩ := a
  obtain ⟨s,n⟩ := g
  have d : changeDir p q=true := by
    cases i : p.2 <;> cases j : q.2 <;> simp [changeDir,Crest.flip,i,j,sign] at s ⊢
  apply stable.more h
  rw [Track.next,d]
  apply f.reverse
  simp only [Parity.orient,disp,power]
  split_ifs <;> omega

theorem stable.prefix (a : stable b p w) (u : Walk) (s : (u++[p]).IsChain switches) :
    ∃ r v, u++p::w=r::v ∧ stable b r v := by
  induction u with
  | nil => exact ⟨p,w,rfl,a⟩
  | cons q u ih =>
    cases u with
    | nil =>
      exact ⟨q,p::w,rfl,a.switch (List.isChain_cons_cons.mp s).1⟩
    | cons r u =>
      obtain ⟨t,v,e,c⟩ := ih (List.isChain_cons_cons.mp s).2
      cases e
      exact ⟨q,_,rfl,c.switch (List.isChain_cons_cons.mp s).1⟩

def baseTail : Walk := [(0,false),(0,false)]

theorem base_stable : stable true (1,false) baseTail :=
  ⟨⟨⟨4,1,3⟩,⟨4,-1,-2⟩⟩,by decide,by unfold margin; decide⟩

theorem one_end (u : Walk) (g : (u++[(1,false)]).IsChain switches) :
    passes true (u++(1,false)::baseTail)=true ∧
    succeeds false (u++(1,false)::baseTail)=false := by
  obtain ⟨r,v,e,f⟩ := base_stable.prefix u g
  refine ⟨by rw [e]; exact f.passes,?_⟩
  apply Bool.eq_false_iff.mpr
  intro t
  exact (by decide : succeeds false ((1,false)::baseTail)≠true) (suffix_success u t)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
