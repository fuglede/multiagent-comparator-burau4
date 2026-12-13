import Proofs.StableTen

/-! The earlier bound follows from the octagon exclusion. -/
namespace Burau4.FoldingHNN

theorem spell_length_ge_eight (v : F) (l : List (ℤˣ × F))
    (hk : rho (foldFree (spell v l)) = 1) (hne : spell v l ≠ 1) :
    8 ≤ l.length := le_trans (by decide : 8 ≤ 10) (spell_length_ge_ten v l hk hne)

theorem stable_length_ge_eight_of_kernel
    (w : HNNExtension.NormalWord.ReducedWord F cEdge aEdge)
    (hk : rho (foldFree (toFree (w.prod edgeEquiv))) = 1)
    (hne : toFree (w.prod edgeEquiv) ≠ 1) : 8 ≤ w.toList.length :=
  le_trans (by decide : 8 ≤ 10) (stable_length_ge_ten_of_kernel w hk hne)

end Burau4.FoldingHNN
