import Proofs.CompassVertexMinimum

/-! Cyclic normal form with complete pairs of opposite colors. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

inductive Paired : List Letter → Prop
  | nil : Paired []
  | step {l : List Letter} {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) (tail : Paired l) :
      Paired ((false,i)::(true,j)::l)

private theorem pairs (l : List Letter) (ha : Apart l) (hz : ∀ d, (d,0) ∉ l)
    (hs : ∀ i w, l ≠ (true,i)::w) (he : ∀ p j, l ≠ p ++ [(false,j)]) :
    Paired l := by
  match l with
  | [] => exact .nil
  | (true,i)::l => exact (hs i l rfl).elim
  | [(false,i)] => exact (he [] i rfl).elim
  | (false,i)::(false,j)::l => exact (ha [] l false i j rfl).elim
  | (false,i)::(true,j)::l =>
    apply Paired.step
    · exact fun h => hz false (by simp [h])
    · exact fun h => hz true (by simp [h])
    apply pairs l ha.tail.tail (fun d hd => hz d (by simp [hd]))
    · rintro k w rfl
      exact ha [(false,i)] w true j k rfl
    · rintro p k rfl
      exact he ((false,i)::(true,j)::p) k rfl

theorem Short.paired {f : F2} {i : ℤ} {l : List Letter} (a : Short f ((false,i)::l))
    (h : l ≠ []) : Paired ((false,i)::l) :=
  pairs _ a.apart a.nz (by simp) (a.wrap h)

theorem normal {f : F2} (h : f ∈ H) (hn : f ≠ 1) :
    (∃ d k, k ≠ (0:ℤ) ∧ Related f (color d ^ k)) ∨
    (∃ l, l ≠ [] ∧ Paired l ∧ Related f (prod l)) := by
  obtain ⟨l,a⟩ := shortest h
  match l with
  | [] =>
    obtain ⟨x,_,he⟩ := a.rel
    exact (hn (by simpa [prod_nil] using he)).elim
  | [(d,k)] =>
    left
    exact ⟨d,k,fun h => a.nz d (by simp [h]),by simpa [prod_cons,prod_nil] using a.rel⟩
  | (false,i)::b::l => exact Or.inr ⟨_,by simp,a.paired (by simp),a.rel⟩
  | (true,i)::(true,j)::l => exact (a.apart [] l true i j rfl).elim
  | (true,i)::(false,j)::l =>
    have b := Short.rotate (p := [(true,i)]) (q := (false,j)::l) a
    exact Or.inr ⟨_,by simp,b.paired (by simp),b.rel⟩

def runs (l : List Letter) := l.map Prod.snd
theorem Paired.no_zero {l : List Letter} (h : Paired l) : (0 : ℤ) ∉ runs l := by
  induction h with
  | nil => simp [runs]
  | step hi hj _ ih => simp [runs,hi.symm,hj.symm] at ih ⊢; exact ih

end
end Burau4.Compass.Signal.Band.Spectrum
