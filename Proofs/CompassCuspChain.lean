import Proofs.CompassCuspOrder

/-! Compose locally certified templates without a global bound on the number of slots. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd width)

inductive Chain : ℕ → ℕ → List Bool → Prop
  | empty (i : ℕ) : Chain i i []
  | piece {i n : ℕ} {l : List Cmd} (he : expand l ≠ []) (hs : stable false false l)
      (hg : i + order false false l < n) :
      Chain i (order false false l) (List.replicate n true ++ expand l)
  | append {i j k : ℕ} {v w : List Bool} :
      Chain i j v → Chain j k w → Chain i k (v++w)

variable {i j n : ℕ} {l r : List Cmd} {w : List Bool}

theorem Chain.flow (h : Chain i j w) : Flow i j w := by
  induction h with
  | empty => exact .empty _
  | piece he hs hg =>
    rw [← hs.exact.2] at hg ⊢
    exact .piece he hg
  | append _ _ ih ih' => exact .append ih ih'

theorem Chain.no_square (h : Chain i j w) (hc : j ≤ i) : ¬ Square w :=
  h.flow.no_square hc

theorem Chain.corner (h : Chain i j w) (hl : stable true false l) (hr : stable false true r)
    (hi : order true false l ≤ i) (hn : j + order false true r < n) :
    pencil (Compass.join (expand l ++ w) n (expand r)) 0 0 ≠ 0 :=
  h.flow.corner (hl.exact.2.le.trans hi) (by rwa [hr.exact.2])

theorem Chain.padded (he : expand l ≠ []) (h : apart (pad l)) (hl : large (width l + 3) l)
    (hn : i + width l + 2 < n) :
    ∃ k ≤ width l + 2, Chain i k (List.replicate n true ++ expand l) :=
  ⟨_,order_le l,.piece he (pad_stable h hl) (by have := order_le l; omega)⟩

end
end Burau4.Compass.Cusp
