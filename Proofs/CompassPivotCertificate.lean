import Proofs.CompassPivotTrace

/-! An even trace equality gives an explicit kernel braid by decoding the reflection path once. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open ReflectionWords TurnCollection

def decode (w : List Bool) : Braid := foldFree (spelling (route none w)).left

theorem decode_spec {w : List Bool} (hn : w ≠ []) (hc : Closed w) (ho : Even w.length)
    (ht : trace (pencil w) = 3*X^high w) : decode w ≠ 1 ∧ rho (decode w) = 1 := by
  have hh := power_iff none hc 1
  rw [pow_one,pow_one,mul_one] at hh
  have he : rep (spelling (route none w)) = 1 :=
    (rep_spelling _).trans (hh.mpr ((trace_even_iff hc ho).mp ht))
  have hr := (List.isChain_append.mp (route_chain none w)).1
  have hs := spelling_ne_one (route none w) hr (by
    intro hz; have := congrArg List.length hz; simp [route_length,hn] at this)
  obtain ⟨x,hx,hk⟩ := extended_kernel he
  rw [decode,hx,SemidirectProduct.left_inl]
  refine ⟨?_,hk⟩
  intro hz
  have hu := foldFree_injective (hz.trans (map_one foldFree).symm)
  exact hs (by rw [hx,hu,map_one])

theorem equal_decode {n : ℕ} {w : List Bool} (hn : 0 < n) (hp : w.count true = n)
    (hq : w.count false = n) (ht : trace (pencil w) = 3*X^n) :
    decode w ≠ 1 ∧ rho (decode w) = 1 := by
  have := counts w
  exact decode_spec (List.length_pos_iff.mp (by omega)) (by unfold Closed; omega)
    (Nat.even_iff.mpr (by omega)) (by rwa [show high w = n by unfold high; omega])

theorem faithful_iff_equal :
    Function.Injective rho ↔ ∀ n : ℕ, 21 ≤ n → ∀ w : List Bool,
      w.count true = n → w.count false = n → trace (pencil w) ≠ 3*X^n := by
  refine ⟨fun hf n hn w hp hq ht => ?_,fun h => faithful_iff_cyclic_trace.mpr ?_⟩
  · obtain ⟨ha,hb⟩ := equal_decode (by omega) hp hq ht
    exact ha (hf (hb.trans (map_one rho).symm))
  · intro n hn s hs
    exact h n hn _ (by simpa using hs.1) (by simpa using hs.2.1)

theorem unfaithful_iff_certificate :
    (∃ b : Braid, b ≠ 1 ∧ rho b = 1) ↔
      ∃ n, 21 ≤ n ∧ ∃ s ∈ family n, trace (pencil (s++[false])) = 3*X^n := by
  constructor
  · rintro ⟨b,hb,hr⟩
    have hf : ¬ Faithful := fun h => hb (h (hr.trans (map_one rho).symm))
    rw [faithful_iff_cyclic_trace] at hf
    push Not at hf
    exact hf
  · rintro ⟨n,hn,s,hs,ht⟩
    exact ⟨decode (s++[false]),equal_decode (n := n) (by omega)
      (by simpa using hs.1) (by simpa using hs.2.1) ht⟩

end
end Burau4.Compass.Pivot
