import Proofs.CompassHeightsArea

/-! Faithfulness via words in PQ, QP, PPP, QQQ with a constrained vertical walk. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot

def Reaches (m : ℕ) (u : List Bool) := ∃ l r, u = l ++ r ∧ rise l = m

structure Shape (m : ℕ) (s : List Piece) : Prop where
  positive : 0 < m
  floor : Band m 0 (spine s)
  roof : Reaches m (spine s)
  level : rise (spine s) = 0
  far : Far s
  origin : position s = (0,0,0)
  size : 21 ≤ (expand s).count false

variable {m n : ℕ} {s : List Piece}

theorem Tight.shape (h : Tight n 1 (expand s)) : Shape (n/3) s := by
  have hn := h.residue
  obtain ⟨v,hv,hs⟩ := h.least.ground h.toIdentityCycle h.band
  have hh := at_least_five hv hs
  have hb : Band (↑(n/3 : ℕ)) 0 (spine s) := by
    rw [← strip_iff,show 3*(↑(n/3 : ℕ) : ℤ)+2 = n by omega]
    simpa using h.band
  refine ⟨by omega,hb,?_,by have := level h.toIdentityCycle; rw [rise_expand] at this; omega,
    h.far,origin h.toIdentityCycle,h.minimum⟩
  by_contra he
  have hs : Band (↑(n/3 : ℕ)-1) 0 (spine s) := by
    intro l r e
    have := hb l r e
    have : rise l ≠ (↑(n/3 : ℕ) : ℤ) := fun hx => he ⟨l,r,e,hx⟩
    omega
  have ht := strip_iff.mpr hs
  rw [show 3*((↑(n/3 : ℕ) : ℤ)-1)+2 = ↑(n-3 : ℕ) by omega] at ht
  have := h.least _ _ _ h.toIdentityCycle ht
  omega

theorem Shape.counts (h : Shape m s) : (expand s).count true = (expand s).count false := by
  have hh := rise_expand s
  rw [h.level] at hh
  unfold rise at hh
  omega

theorem Shape.bound (h : Shape m s) : 2*m ≤ (spine s).length := by
  obtain ⟨l,r,he,hl⟩ := h.roof
  have hz := h.level
  rw [he,rise_append] at hz
  rw [he,List.length_append,← Compass.counts l,← Compass.counts r]
  unfold rise at hz hl
  omega

theorem faithful_iff_shape :
    Function.Injective rho ↔ ∀ m s, Shape m s →
      trace (pencil (expand s)) ≠ 3*X^((expand s).count false) := by
  refine ⟨fun hf m s h => faithful_iff_equal.mp hf _ h.size _ h.counts rfl,fun ht => ?_⟩
  by_contra hf
  obtain ⟨n,s,hs⟩ := failure_packed hf
  exact ht _ _ hs.shape ((balanced_trace_iff hs.positive hs.equal).mpr hs.toIdentityCycle)

theorem shape_decode (h : Shape m s)
    (ht : trace (pencil (expand s)) = 3*X^((expand s).count false)) :
    decode (expand s) ≠ 1 ∧ rho (decode (expand s)) = 1 :=
  equal_decode (by have := h.size; omega) h.counts rfl ht

end
end Burau4.Compass.Heights
