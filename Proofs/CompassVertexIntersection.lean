import Proofs.CompassVertexClassify

/-! A moved line forces the two vertex words to be simultaneously peripheral or pure. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

def Moves (x : F2) := X x 1 0 ≠ 0 ∨ X x 2 0 ≠ 0

theorem two_splits {f g x : F2} {k l : ℤ} (a : Vertex f) (b : Vertex g)
    (e : X f 0 0 = T (-k)) (t : X g 0 0 = T (-l)) (hm : Moves x)
    (he : X f * X x = X x * X g) : Split f k (-l) ∧ Split g l (-k) := by
  have u := congrArg (fun A : M => A 1 0) he
  have v := congrArg (fun A : M => A 2 0) he
  simp [Matrix.mul_apply,Fin.sum_univ_three,a.side.1,a.side.2,b.side.1,b.side.2,t] at u v
  have h := of_eigen a e u v hm
  refine ⟨h,t,?_⟩
  have ht := trace_eq he
  rw [Matrix.trace_fin_three,Matrix.trace_fin_three,add_assoc,add_assoc,e,t] at ht
  change _ + plane (X f) = _ + plane (X g) at ht
  rw [h.trace,← add_assoc,add_comm (T (-k)),add_assoc] at ht
  rw [← add_left_cancel ht,show k - -l = l - -k by omega]

theorem alternatives {f g x : F2} (a : f ∈ H) (b : g ∈ H) (hn : f ≠ 1) (hm : Moves x)
    (he : X f * X x = X x * X g) :
    (∃ (k : ℤ) (d e : Bool), k ≠ 0 ∧ Related f (color d ^ k) ∧ Related g (color e ^ (-k))) ∨
    (∃ n : ℤ, n ≠ 0 ∧ Related f (loop ^ n) ∧ Related g (loop ^ n)) := by
  have hg : g ≠ 1 := by
    intro hz
    subst g
    apply hn
    apply inj_H a H.one_mem
    rw [map_one]
    exact trace_test _ (by rw [trace_eq he,X_one,Matrix.trace_fin_three]; simp; norm_num)
  obtain ⟨k,s⟩ := scalar (vertex_of_mem a)
  obtain ⟨l,t⟩ := scalar (vertex_of_mem b)
  obtain ⟨hf,hu⟩ := two_splits (vertex_of_mem a) (vertex_of_mem b) s t hm he
  obtain ⟨hk,hp⟩ := classify a hn hf
  obtain ⟨hl,hq⟩ := classify b hg hu
  rcases hp with ⟨h, d, r⟩ | ⟨h,n,hn',r⟩ <;>
    rcases hq with ⟨j,e,u⟩ | ⟨j,m,hm',u⟩
  · exact .inl ⟨k,d,e,hk,r,by rwa [show -k = l by omega]⟩
  · omega
  · omega
  · exact .inr ⟨n,by omega,r,by rwa [show n=m by omega]⟩

end
end Burau4.Compass.Signal.Band.Spectrum
