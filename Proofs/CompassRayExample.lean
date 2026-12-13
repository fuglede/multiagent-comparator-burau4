import Proofs.CompassRayBalance

/-! A family with zero signed growth on each individual axis
but a nontrivial reduced word, in arbitrary fixed surroundings. -/
namespace Burau4.Compass.Ray
open Cmd
noncomputable section

def crossing (m n : ℕ) : List Cmd :=
  [.grow true m, .fixed false, .grow true n, .fixed true, .fixed true,
   .grow false m, .fixed false, .fixed false, .fixed true, .grow false n]

theorem crossing_axes (m n : ℕ) : axes (crossing m n) =
    [⟨1,0,m⟩,⟨3,0,n⟩,⟨1,m,0⟩,⟨3,n,0⟩] := rfl

theorem crossing_total (f : Axis → ℤ) (m n : ℕ) :
    total f (axes (crossing m n)) = 0 := by
  rw [crossing_axes]
  simp [total,tally]

theorem crossing_reduced {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Reduced (axes (crossing m n)) := by
  rw [crossing_axes]
  constructor
  · simp [hm.ne',hn.ne',hm.ne,hn.ne]
  · simp [List.isChain_cons_cons]

def frameWord (w : List Bool) := w.map Cmd.fixed

theorem framed (l : List Cmd) (u v : List Bool) (k : ℕ) :
    word k (frameWord u ++ l ++ frameWord v) = u ++ word k l ++ v := by
  have he (r : List Bool) : word k (frameWord r) = r := by
    induction r <;> simp [frameWord,word, *] at *
  rw [word_append,word_append,he,he]

theorem framed_width (l : List Cmd) (u v : List Bool) :
    width (frameWord u ++ l ++ frameWord v) = u.length + width l + v.length := by
  have he (r : List Bool) : width (frameWord r) = r.length := by
    induction r <;> simp [frameWord,width,word,slots, *] at *; omega
  rw [width_append,width_append,he,he]

theorem framed_axes (l : List Cmd) (u v : List Bool) (hr : Reduced (axes l)) (hn : axes l ≠ []) :
    Reduced (axes (frameWord u ++ l ++ frameWord v)) ∧ axes (frameWord u ++ l ++ frameWord v) ≠ [] := by
  have ht (r : List Cmd) : axes (r ++ frameWord v) = axes r := by
    induction r with
    | nil =>
      simp only [List.nil_append]
      induction v <;> simp_all [frameWord,axes]
    | cons c r ih => cases c <;> simp [axes,ih]
  rw [ht]
  induction u with
  | nil => exact ⟨hr,hn⟩
  | cons d u ih =>
    have hi : Function.Injective (act d) := by
      intro a b
      revert d a b
      decide
    rw [show frameWord (d::u) ++ l = .fixed d :: (frameWord u ++ l) from rfl,axes]
    refine ⟨⟨List.forall_mem_map.mpr (fun x hx => ih.1.1 x hx),?_⟩,by simp [ih.2]⟩
    rw [List.isChain_map]
    simpa only [turn,hi.ne_iff] using ih.1.2

theorem crossing_full {m n k : ℕ} (u v : List Bool) (hm : 0 < m) (hn : 0 < n)
    (hk : u.length + 14 + v.length < 6*k) :
    Full (pencil (u ++ word k (crossing m n) ++ v)) := by
  obtain ⟨hr,he⟩ := framed_axes _ u v (crossing_reduced hm hn) (by rw [crossing_axes]; simp)
  have hw : width (frameWord u ++ crossing m n ++ frameWord v) < 6*k := by
    rw [framed_width,show width (crossing m n) = 14 by simp [width,crossing,slots,word]]
    exact hk
  rw [← framed]
  intro i j hz
  have hh := entry_all hw hz
  exact not_full _ i j (Set.infinite_univ.mono fun t _ => hh t) (hr.full he)

end
end Burau4.Compass.Ray
